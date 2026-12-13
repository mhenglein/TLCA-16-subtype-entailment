"""Reject proof holes and unchecked declarations outside Lean comments."""
from pathlib import Path
import re

ROOT = Path(__file__).resolve().parents[1] / "lean"
FORBIDDEN = re.compile(r"\b(?:sorry|sorryAx|admit|native_decide|implemented_by|axiom|opaque|unsafe)\b")
BLOCK = re.compile(r"/-|-/")
TOKEN = re.compile(r'/-|-/|--|"(?:[^"\\]|\\.)*"')


def check(path, source):
    depth = 0
    for number, line in enumerate(source.splitlines(), 1):
        start = 0
        while start < len(line):
            if depth:
                # String and line-comment syntax has no effect inside block comments.
                token = BLOCK.search(line, start)
                if not token:
                    break
                depth += 1 if token[0] == "/-" else -1
            else:
                token = TOKEN.search(line, start)
                match = FORBIDDEN.search(line, start, token.start() if token else len(line))
                if match:
                    raise ValueError(f"{path}:{number}: unexpected {match[0]}")
                if not token or token[0] == "--":
                    break
                if token[0] == "/-":
                    depth = 1
            start = token.end()
    if depth:
        raise ValueError(f"{path}: unclosed block comment")


if __name__ == "__main__":
    files = sorted(ROOT.glob("*.lean")) + sorted((ROOT / "Subtail").rglob("*.lean"))
    for path in files:
        check(path, path.read_text())
    print(f"Checked {len(files)} Lean sources")
