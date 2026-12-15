"""Check the separate Imprimatur references against the paper's declaration map."""
import json
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent
sys.path.insert(0, str(ROOT))
from paper.check import declaration_line

PIN = re.compile(r"\\leancheck\[stmt=[0-9a-f]{12}, sig=[0-9a-f]{12}\]\{([^{}]+)\}")


def references(rows, lines):
    """Require one pinned group per result, in map order, including definitions."""
    if not rows or len(lines) != 2 * len(rows):
        raise ValueError("Expected a label and a pinned check for every result in paper/lean-map.json")
    expected = {}
    for i, row in enumerate(rows):
        label = row["id"]
        match = PIN.fullmatch(lines[2 * i + 1])
        if lines[2 * i] != "% " + label or not match:
            raise ValueError(f"statements.tex:{2 * i + 1}: expected {label} and a pinned leancheck")
        keys = match[1].split(", ")
        if len(keys) != len(row["declarations"]):
            raise ValueError(f"{label}: wrong number of references")
        for key, (module, name) in zip(keys, row["declarations"], strict=True):
            path, line = declaration_line(module, name)
            source = {"path": path.relative_to(ROOT / "lean").as_posix(), "line": line}
            if not key.startswith("Subtail.") or not key.endswith("." + name):
                raise ValueError(f"{label}: expected {module}.{name}, found {key}")
            if key in expected and expected[key] != source:
                raise ValueError(f"{label}: conflicting sources for {key}")
            expected[key] = source
    return expected


def check_sources(expected, entries):
    """Match the actual compiled declaration, including names shared by modules."""
    if entries.keys() != expected.keys():
        raise ValueError("Extracted declarations differ from the mapped references")
    for key, source in expected.items():
        entry = entries[key]
        if entry["decl"] != key or entry["source"] != source:
            raise ValueError(f"{key}: expected {source}, extracted {entry['source']}")


def main():
    rows = json.loads((ROOT / "paper/lean-map.json").read_text())["entries"]
    expected = references(rows, (HERE / "statements.tex").read_text().splitlines())
    # Export from the current build in a fresh directory, never a previous bundle.
    with tempfile.TemporaryDirectory() as tmp:
        work = Path(tmp) / "imprimatur"
        work.mkdir()
        (Path(tmp) / "lean").symlink_to(ROOT / "lean", target_is_directory=True)
        for name in ("statements.tex", "imprimatur.toml"):
            shutil.copyfile(HERE / name, work / name)
        subprocess.run(["imprimatur", "check", "--no-install"], cwd=work, check=True)
        bundle = json.loads((work / ".imprimatur/bundle.json").read_text())
        check_sources(expected, bundle["entries"])
    count = sum(len(row["declarations"]) for row in rows)
    print(f"Verified {len(rows)} results, {count} references, {len(expected)} distinct declarations.")


if __name__ == "__main__":
    try:
        main()
    except ValueError as error:
        sys.exit(str(error))
    except subprocess.CalledProcessError as error:
        sys.exit(error.returncode)
