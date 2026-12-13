#!/usr/bin/env python3
"""Build the canonical editable LaTeX manuscript with Tectonic."""
from __future__ import annotations

import hashlib
import json
import os
from pathlib import Path
import shutil
import subprocess
import tempfile
from zipfile import ZipFile, ZipInfo

ROOT = Path(__file__).resolve().parents[1]
PAPER = ROOT / "paper"
OUT = ROOT / "output" / "pdf"
SOURCE = OUT / "subtail-paper.tex"
PDF = OUT / "subtail-paper.pdf"
PACKAGE = OUT / "subtail-paper-source.zip"
LOG = OUT / "subtail-paper.log"
SOURCE_DATE_EPOCH = "1797110400"

# These are the files that affect the documented check or the rendered PDF.
# The LaTeX source includes the formatted bibliography and local macros.
SOURCE_PATHS = (
    SOURCE,
    PAPER / "build.py",
    PAPER / "check.py",
    PAPER / "lean-map.json",
    PAPER / "references.bib",
)


def run(args, **kwargs):
    return subprocess.run(args, cwd=ROOT, check=True, text=True, **kwargs)


def source_matches_revision(revision: str) -> bool:
    for path in SOURCE_PATHS:
        result = subprocess.run(
            ["git", "show", f"{revision}:{path.relative_to(ROOT).as_posix()}"],
            cwd=ROOT,
            capture_output=True,
        )
        if result.returncode != 0 or result.stdout != path.read_bytes():
            return False
    return True


def main() -> None:
    if not shutil.which("tectonic"):
        raise SystemExit("Missing tectonic; see paper/README.md")
    if not SOURCE.is_file():
        raise SystemExit(f"Missing canonical LaTeX source: {SOURCE}")

    run(["python3", "paper/check.py"])
    revision = run(["git", "rev-parse", "HEAD"], capture_output=True).stdout.strip()
    if not source_matches_revision(revision):
        raise SystemExit("Commit the edited source and build inputs before publishing the paper.")
    OUT.mkdir(parents=True, exist_ok=True)

    # The TeX file compiles alone, including the bibliography.  The fixed epoch
    # keeps the PDF metadata reproducible across clean checkouts.
    env = os.environ.copy()
    env["SOURCE_DATE_EPOCH"] = SOURCE_DATE_EPOCH
    with tempfile.TemporaryDirectory(prefix="tlca16-paper-") as temp:
        scratch = Path(temp)
        shutil.copyfile(SOURCE, scratch / SOURCE.name)
        built_pdf = scratch / PDF.name
        built_log = scratch / LOG.name
        try:
            run([
                "tectonic", str(scratch / SOURCE.name),
                "--outdir", str(scratch), "--keep-logs", "--reruns", "2",
            ], env=env)
        finally:
            if built_log.is_file():
                shutil.copyfile(built_log, LOG)
        if not built_pdf.is_file() or not built_log.is_file():
            raise RuntimeError("Tectonic did not produce the expected PDF and log")
        log_text = built_log.read_text(errors="replace")
        bad = ("Missing character:", "Overfull \\hbox", "Overfull \\vbox",
               "undefined references", "undefined citations", "LaTeX Warning:",
               "Package hyperref Warning:", "multiply defined")
        if any(marker in log_text for marker in bad):
            raise RuntimeError("Typesetting or reference error. Inspect output/pdf/subtail-paper.log.")
        shutil.copyfile(built_pdf, PDF)

    # Fixed ZIP metadata keeps the standalone download reproducible.
    with ZipFile(PACKAGE, "w") as bundle:
        for path in (SOURCE, PAPER / "references.bib"):
            bundle.writestr(ZipInfo(path.name), path.read_bytes())

    mapping = json.loads((PAPER / "lean-map.json").read_text())
    manifest = {
        "status": "Canonical LaTeX manuscript",
        "canonical_source": SOURCE.relative_to(ROOT).as_posix(),
        "repository_revision_at_render": revision,
        "source_files_match_render_revision": source_matches_revision(revision),
        "mathematical_source_revisions": sorted({
            row.get("source_revision", mapping["source_revision"])
            for row in mapping["entries"]
        }),
        "tools": {
            "tectonic": run(["tectonic", "--version"], capture_output=True).stdout.splitlines()[0],
        },
        "source_date_epoch": int(SOURCE_DATE_EPOCH),
        "sources": {
            path.relative_to(ROOT).as_posix(): hashlib.sha256(path.read_bytes()).hexdigest()
            for path in SOURCE_PATHS
        },
        "package_sha256": hashlib.sha256(PACKAGE.read_bytes()).hexdigest(),
        "pdf_sha256": hashlib.sha256(PDF.read_bytes()).hexdigest(),
        "validation": "LaTeX checked by paper/check.py and compiled directly with Tectonic.",
    }
    (OUT / "subtail-paper-manifest.json").write_text(json.dumps(manifest, indent=2) + "\n")
    print(PDF)
    print(PACKAGE)


if __name__ == "__main__":
    main()
