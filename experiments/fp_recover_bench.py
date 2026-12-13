"""Pair the previous and incremental nested solvers on the same inputs."""
from pathlib import Path
import subprocess
import sys
import tempfile

root = Path(__file__).resolve().parents[1]
mode, *args = sys.argv[1:]
if mode in ("one", "rebuild"):
    file = "fp_sparse_bench.lean"
    edits = [
        ("import Subtail.FPSparseCheck", "import Subtail.FPRecoverEval"),
        ("[Dom D] [EnumF D]", "[Dom D] [EnumF D] [Nest.Code D]"),
        ("if sparse then Sparse.check I T B else Max.check I T B true",
         "if sparse then Recover.check I T B 1 else Nest.check I T B 1"),
        ('if sparse then "sparse" else "max"', 'if sparse then "recover" else "nested"'),
    ]
    if len(args) != 1 or not args[0].isdigit():
        raise SystemExit("one requires a round count")
elif mode == "two":
    file = "fp_nest_bench.lean"
    edits = [
        ("import Subtail.FPNestEval", "import Subtail.FPRecoverEval"),
        ("if both then Nest.check I T R 2 else Sparse.check I (pre I T) R",
         "if both then Recover.check I T R 2 else Nest.check I T R 2"),
        ('if both then "nested" else "sparse-pre"', 'if both then "recover" else "nested"'),
        ('sample [true] r "finish"', 'sample modes r "finish"'),
        ('sample [true] r (if block', 'sample modes r (if block'),
        ("Nest.check loop (test true)", "Recover.check loop (test true)"),
    ]
    if not args or args[0] not in ("all", "single", "bool", "finish", "chain", "trace", "control"):
        raise SystemExit("two requires a benchmark or trace name")
else:
    raise SystemExit("select one, rebuild or two")

source = (root / "experiments" / file).read_text()
for old, new in edits:
    if source.count(old) != 1:
        raise ValueError(f"Unexpected baseline: {old}")
    source = source.replace(old, new)
if mode == "rebuild":
    control = (root / "experiments/fp_recover_control.lean").read_text()
    source = source.replace("import Subtail.FPTerminal", control)
    source = source.replace("else Nest.check I T B 1", "else Control.check I T B")
    source = source.replace('else "nested"', 'else "rebuild"')
(root / "tmp").mkdir(exist_ok=True)
with tempfile.TemporaryDirectory(dir=root / "tmp") as work:
    driver = Path(work) / "Compare.lean"
    driver.write_text(source)
    subprocess.run(["lake", "env", "lean", "--run", str(driver), *args],
                   cwd=root / "lean", check=True)
