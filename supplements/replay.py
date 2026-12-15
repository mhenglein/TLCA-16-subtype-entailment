"""Rebuild the C030 budget modules and replay their import closure from scratch."""
import hashlib
import os
from pathlib import Path
import re
import subprocess
import tempfile
import time

HERE = Path(__file__).resolve().parent
SRC = HERE.parent / "lean"
ENTRY = "Subtail.TerminalBudgetAudit"


def main():
    env = dict(os.environ, LEAN_NUM_THREADS="1")
    env.pop("LEAN_SYSROOT", None)
    env.pop("LEAN_PATH", None)

    def run(*args, stdin=None):
        result = subprocess.run(args, cwd=SRC, env=env, input=stdin, text=True,
                                stdout=subprocess.PIPE, stderr=subprocess.STDOUT, timeout=600)
        if result.stdout:
            print(result.stdout.rstrip(), flush=True)
        result.check_returncode()
        return result.stdout.strip()

    pin = (SRC / "lean-toolchain").read_text().strip().split(":")[-1].lstrip("v")
    if "version " + pin + "," not in run("lean", "--version"):
        raise SystemExit("Expected Lean " + pin)
    checker = Path(run("lean", "--print-prefix")) / "bin" / "leanchecker"
    seen = set()
    began = time.monotonic()
    with tempfile.TemporaryDirectory(prefix="tlca-replay-") as directory:
        out = Path(directory)
        env["LEAN_PATH"] = directory

        def visit(module):
            if module in seen or module.split(".")[0] in {"Init", "Lean", "Std", "Lake"}:
                return
            rel = Path(module.replace(".", "/") + ".lean")
            source = SRC / rel
            for dep in re.findall(r"^(?:public +)?import +([A-Za-z_][A-Za-z0-9_.]*)",
                                  source.read_text(), re.M):
                visit(dep)
            obj = out / rel.with_suffix(".olean")
            obj.parent.mkdir(parents=True, exist_ok=True)
            print("building", module, hashlib.sha256(source.read_bytes()).hexdigest(), flush=True)
            run("lean", "-o", obj, rel)
            seen.add(module)

        visit(ENTRY)
        print("compiled", len(seen), "modules", flush=True)
        run(checker, "--fresh", "-v", ENTRY)
        audit = run("lean", "--stdin", stdin=(HERE / "Audit.lean").read_text())
        for suffix in ("Pilot", "Starts", "Audit"):
            if "declarations in Subtail.TerminalBudget" + suffix not in audit:
                raise SystemExit("Missing module audit for " + suffix)
        print("PASS", ENTRY, round(time.monotonic() - began, 2), "seconds")


if __name__ == "__main__":
    main()
