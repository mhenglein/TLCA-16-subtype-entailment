"""Paired native decisions and separate traces for the equality shortcuts."""

from __future__ import annotations

import argparse
import csv
import os
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile

from fp_poset_bench import ROOT, measure


# Expected representative, then number of forced cut thunks under the new rule.
CASES = {
    "equal64": (4, 0), "equal512": (4, 0), "equal2048": (4, 0),
    "hidden64": (4, None), "lower64": (3, None),
    "finish5": (4, 6), "finish6": (4, 7), "finish7": (4, 8),
    "late6": (3, 7), "accept6": (4, 1),
}
MODES = ("poset", "equal")


def trace_at(path: Path, before: str, after: str) -> None:
    source = path.read_text()
    if source.count(before) != 1:
        raise ValueError(f"expected one trace point in {path}")
    path.write_text(source.replace(before, after))


def build(directory: Path, probes: bool) -> Path:
    """Build only from Lean sources. Trace only in a separate, untimed package."""
    lib = directory / "Subtail"
    shutil.copytree(ROOT / "lean/Subtail", lib)
    shutil.copyfile(ROOT / "lean/lean-toolchain", directory / "lean-toolchain")
    shutil.copyfile(ROOT / "experiments/fp_equal_witness.lean", directory / "EqualWitness.lean")
    shutil.copyfile(ROOT / "experiments/fp_equal_bench.lean", directory / "Main.lean")
    if probes:
        trace_at(lib / "FPOverlapSelect.lean", "Thunk.mk fun _ => Max.oldSolution",
                 'Thunk.mk fun _ =>\n    dbg_trace "cut"\n    Max.oldSolution')
        trace_at(lib / "FPPosetCompare.lean", "    let xs := EnumF.all.map",
                 '    dbg_trace "index"\n    let xs := EnumF.all.map')
    (directory / "lakefile.toml").write_text(
        '''name = "tlca16_equal_bench"

[[lean_lib]]
name = "Subtail"

[[lean_lib]]
name = "EqualWitness"

[[lean_exe]]
name = "bench"
root = "Main"
''')
    env = os.environ.copy()
    env.setdefault("LEAN_NUM_THREADS", "2")
    subprocess.run(["lake", "build", "bench"], cwd=directory,
                   env=env, stdout=sys.stderr, check=True)
    return directory / ".lake/build/bin/bench"


def trace(binary: Path, cases: list[str]) -> None:
    writer = csv.writer(sys.stdout, lineterminator="\n")
    writer.writerow(("case", "mode", "kept", "cuts_forced", "indexes_built"))
    for case in cases:
        kept, expected = CASES[case]
        for mode in MODES:
            proc = subprocess.run([binary, mode, case, "inspect"], check=True, timeout=120,
                                  text=True, capture_output=True)
            events = proc.stderr.splitlines()
            if proc.stdout.strip() != f"{case},{mode},{kept}" or set(events) - {"cut", "index"}:
                raise ValueError(f"unexpected trace for {case} {mode}: {proc.stdout}{proc.stderr[:200]}")
            cuts, indexes = events.count("cut"), events.count("index")
            if mode == "equal" and expected is not None:
                if (cuts, indexes) != (expected, 0):
                    raise ValueError(f"{case}: expected {expected} cuts, got {cuts}, {indexes} indexes")
            elif mode == "poset":
                if not cuts:
                    raise ValueError(f"missing baseline probes in {case}")
                old = cuts, indexes
            elif (cuts, indexes) != old:
                raise ValueError(f"unexpected fallback work in {case}")
            writer.writerow((case, mode, kept, cuts, indexes))
            sys.stdout.flush()


def trials(binary: Path, cases: list[str], repeats: int) -> None:
    writer = csv.writer(sys.stdout, lineterminator="\n")
    writer.writerow(("round", "case", "mode", "result", "elapsed_ns", "peak_rss_bytes"))
    for trial in range(1, repeats + 1):
        for case in cases:
            for mode in MODES if trial % 2 else MODES[::-1]:
                result, elapsed, rss = measure(binary, case, mode)
                expected = "true" if case == "accept6" else "false"
                if result != expected:
                    raise ValueError(f"wrong result in {case} {mode}: {result}")
                writer.writerow((trial, case, mode, result, elapsed, rss))
                sys.stdout.flush()


def main() -> None:
    parser = argparse.ArgumentParser()
    parser.add_argument("--probes", action="store_true")
    parser.add_argument("--repeats", type=int, default=6)
    parser.add_argument("--cases", nargs="+", choices=CASES, default=list(CASES))
    args = parser.parse_args()
    if not args.probes and sys.platform != "darwin":
        parser.error("Peak RSS measurement requires macOS /usr/bin/time -l.")
    if args.repeats < 1:
        parser.error("--repeats must be positive")
    with tempfile.TemporaryDirectory(prefix="tlca16-equal-") as name:
        binary = build(Path(name), args.probes)
        if args.probes:
            trace(binary, args.cases)
        else:
            trials(binary, args.cases, args.repeats)


if __name__ == "__main__":
    main()
