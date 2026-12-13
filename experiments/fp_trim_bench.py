"""Run six paired trials per case on macOS. Write raw CSV to stdout."""

import csv
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parents[1]
CASES = ("overlap", "blocked", "delayed", "ramp", "fork8", "chain2",
         "dense256", "stress256", "stress512", "stress1024")


def build(directory):
    """Use the pinned toolchain and an isolated native target."""
    shutil.copytree(ROOT / "lean/Subtail", directory / "Subtail")
    shutil.copyfile(ROOT / "lean/lean-toolchain", directory / "lean-toolchain")
    shutil.copyfile(ROOT / "experiments/fp_trim_bench.lean", directory / "Main.lean")
    (directory / "lakefile.toml").write_text('''name = "tlca16_trim_bench"

[[lean_lib]]
name = "Subtail"

[[lean_exe]]
name = "bench"
root = "Main"
''')
    subprocess.run(["lake", "build", "bench"], cwd=directory,
                   stdout=sys.stderr, check=True)
    return directory / ".lake/build/bin/bench"


def measure(binary, case, mode):
    run = subprocess.run(["/usr/bin/time", "-l", binary, mode, case],
                         text=True, capture_output=True)
    rss = re.search(r"(\d+)\s+maximum resident set size", run.stderr)
    fields = run.stdout.strip().split(",")
    if run.returncode or not rss or len(fields) != 4 or fields[:2] != [case, mode]:
        raise RuntimeError(f"{case} {mode}: {run.stdout} {run.stderr}")
    elapsed, peak = int(fields[3]), int(rss[1])
    if elapsed <= 0 or peak <= 0 or fields[2] not in ("true", "false"):
        raise ValueError(f"invalid reading for {case} {mode}")
    return fields[2], elapsed, peak


def benchmark(binary):
    writer = csv.writer(sys.stdout, lineterminator="\n")
    writer.writerow(("round", "case", "mode", "result", "elapsed_ns", "peak_rss_bytes"))
    for trial in range(1, 7):
        modes = ("baseline", "trim") if trial % 2 else ("trim", "baseline")
        for case in CASES:
            first = measure(binary, case, modes[0])
            second = measure(binary, case, modes[1])
            if first[0] != second[0]:
                raise RuntimeError(f"decision mismatch for {case}")
            writer.writerow((trial, case, modes[0], *first))
            writer.writerow((trial, case, modes[1], *second))
            sys.stdout.flush()


if __name__ == "__main__":
    if sys.platform != "darwin":
        raise SystemExit("This benchmark uses macOS /usr/bin/time -l for peak RSS.")
    with tempfile.TemporaryDirectory(prefix="tlca16-trim-") as tmp:
        benchmark(build(Path(tmp)))
