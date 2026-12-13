"""Run paired live-class substitution measurements on macOS.

Each trial starts a fresh native process and records the evaluator's decision
time together with the whole process's peak resident set. The temporary Lake
package is isolated from the repository's build directory.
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
CASES = (
    "overlap", "blocked", "delayed", "ramp", "crossing", "incomparable",
    "chain2", "fork8", "fork64", "fork256", "fork512", "fork1024", "dense256",
    "stress256",
)


def build(directory: Path) -> Path:
    """Copy only source inputs into a fresh native Lake package."""
    shutil.copytree(ROOT / "lean/Subtail", directory / "Subtail")
    shutil.copyfile(ROOT / "lean/lean-toolchain", directory / "lean-toolchain")
    shutil.copyfile(ROOT / "experiments/fp_live_bench.lean", directory / "Main.lean")
    (directory / "lakefile.toml").write_text(
        '''name = "tlca16_live_bench"

[[lean_lib]]
name = "Subtail"

[[lean_exe]]
name = "bench"
root = "Main"
''',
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
        text=True,
        capture_output=True,
        check=False,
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
        modes = ("trim", "live") if trial % 2 else ("live", "trim")
        for case in cases:
            first = measure(binary, case, modes[0])
            second = measure(binary, case, modes[1])
            if first[0] != second[0]:
                raise RuntimeError(f"decision mismatch for {case}: {first} {second}")
            writer.writerow((trial, case, modes[0], *first))
            writer.writerow((trial, case, modes[1], *second))
            sys.stdout.flush()


def main() -> int:
    if sys.platform != "darwin":
        raise SystemExit("This benchmark uses macOS /usr/bin/time -l for peak RSS.")
    parser = argparse.ArgumentParser()
    parser.add_argument("--repeats", type=int, default=6)
    parser.add_argument("--cases", nargs="+", choices=CASES, default=CASES)
    parser.add_argument("--shapes", action="store_true", help="run graph checks and print counts only")
    args = parser.parse_args()
    if args.repeats < 1:
        raise SystemExit("--repeats must be positive")
    with tempfile.TemporaryDirectory(prefix="tlca16-live-") as name:
        binary = build(Path(name))
        if args.shapes:
            subprocess.run([binary, "shapes"], check=True)
        else:
            run(binary, tuple(args.cases), args.repeats)
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
