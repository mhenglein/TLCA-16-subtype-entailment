"""Benchmark the overlapping-range certificate against Live.

Each trial starts a fresh native process and records the forced decision time
and whole-process peak resident set on macOS.
"""

from __future__ import annotations

import argparse
import csv
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tempfile


ROOT = Path(__file__).resolve().parents[1]
CASES = ("one", "blocked", "delayed", "crossing", "incomparable", "chain2",
         "separated", "close256", "fork8", "fork64", "fork256", "fork512")


def build(directory: Path) -> Path:
    """Copy source inputs into a fresh native Lake package."""
    shutil.copytree(ROOT / "lean/Subtail", directory / "Subtail")
    shutil.copyfile(ROOT / "lean/lean-toolchain", directory / "lean-toolchain")
    shutil.copyfile(ROOT / "experiments/fp_overlap_bench.lean", directory / "Main.lean")
    (directory / "lakefile.toml").write_text(
        '''name = "tlca16_overlap_bench"\n\n[[lean_lib]]\nname = "Subtail"\n\n[[lean_exe]]\nname = "bench"\nroot = "Main"\n''',
        encoding="utf-8",
    )
    subprocess.run(["lake", "build", "bench"], cwd=directory,
                   stdout=sys.stderr, check=True)
    binary = directory / ".lake/build/bin/bench"
    if not binary.is_file():
        raise RuntimeError(f"native executable missing at {binary}")
    return binary


def measure(binary: Path, case: str, mode: str) -> tuple[str, int, int]:
    completed = subprocess.run(
        ["/usr/bin/time", "-l", str(binary), mode, case],
        text=True, capture_output=True, check=False,
    )
    rss = re.search(r"(\d+)\s+maximum resident set size", completed.stderr)
    fields = completed.stdout.strip().split(",")
    if completed.returncode or not rss or len(fields) != 4:
        raise RuntimeError(f"{case} {mode}: {completed.stdout}{completed.stderr}")
    if fields[:2] != [case, mode]:
        raise RuntimeError(f"unexpected output for {case} {mode}: {fields}")
    result, elapsed = fields[2], int(fields[3])
    peak = int(rss.group(1))
    if result not in ("true", "false") or elapsed <= 0 or peak <= 0:
        raise RuntimeError(f"invalid measurement for {case} {mode}: {fields}")
    return result, elapsed, peak


def run(binary: Path, cases: tuple[str, ...], repeats: int) -> None:
    writer = csv.writer(sys.stdout, lineterminator="\n")
    writer.writerow(("round", "case", "mode", "result", "elapsed_ns", "peak_rss_bytes"))
    for trial in range(1, repeats + 1):
        modes = ("live", "overlap") if trial % 2 else ("overlap", "live")
        for case in cases:
            first = measure(binary, case, modes[0])
            second = measure(binary, case, modes[1])
            if first[0] != second[0]:
                raise RuntimeError(f"decision mismatch for {case}: {first} {second}")
            writer.writerow((trial, case, modes[0], *first))
            writer.writerow((trial, case, modes[1], *second))
            sys.stdout.flush()


def check_probes(binary: Path) -> None:
    """Check the native tree forces each expected cut row once."""
    proc = subprocess.run([binary, "probes"], capture_output=True, text=True, check=True)
    rows = {}
    for line in proc.stderr.splitlines():
        kind, case, raw = line.split(",")
        if kind != "probe":
            raise ValueError(f"unexpected probe record {line}")
        rows.setdefault(case, []).append(int(raw))
    expected = {"witness": [0, 3, 4, 7],
                "close256": [x for x in range(256) if x % 4 in (0, 3)]}
    for n in (8, 64, 256, 512):
        width = 2 * (n + 1)
        expected[f"fork{n}"] = [i * width + delta for i in range(4) for delta in (0, width - 1)]
    if {case: sorted(xs) for case, xs in rows.items()} != expected:
        raise RuntimeError(f"unexpected probes {rows}")
    writer = csv.writer(sys.stdout, lineterminator="\n")
    writer.writerow(("case", "rows", "distinct_inputs"))
    for case, xs in rows.items():
        writer.writerow((case, len(xs), len(set(xs))))


def main() -> int:
    if sys.platform != "darwin":
        raise SystemExit("This benchmark uses macOS /usr/bin/time -l for peak RSS.")
    parser = argparse.ArgumentParser()
    parser.add_argument("--repeats", type=int, default=6)
    parser.add_argument("--cases", nargs="+", choices=CASES, default=CASES)
    checks = parser.add_mutually_exclusive_group()
    checks.add_argument("--shapes", action="store_true")
    checks.add_argument("--probes", action="store_true")
    args = parser.parse_args()
    if args.repeats < 1:
        raise SystemExit("--repeats must be positive")
    with tempfile.TemporaryDirectory(prefix="tlca16-overlap-") as name:
        binary = build(Path(name))
        if args.probes:
            check_probes(binary)
        elif args.shapes:
            subprocess.run([binary, "shapes"], check=True)
        else:
            run(binary, tuple(args.cases), args.repeats)
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
