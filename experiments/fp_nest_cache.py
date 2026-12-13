"""Run the existing paired cases with cache reuse as the only new variable."""
from pathlib import Path
import subprocess
import sys
import tempfile

root = Path(__file__).resolve().parents[1]
source = (root / 'experiments/fp_sparse_bench.lean').read_text()
for old, new in [
    ('import Subtail.FPSparseCheck', 'import Subtail.FPNestCache'),
    ('else Max.check I T B true', 'else Nest.reuse I T B'),
    ('else "max"', 'else "reuse"'),
]:
    if source.count(old) != 1:
        raise ValueError(f'Unexpected baseline: {old}')
    source = source.replace(old, new)
(root / 'tmp').mkdir(exist_ok=True)
with tempfile.TemporaryDirectory(dir=root / 'tmp') as work:
    driver = Path(work) / 'Compare.lean'
    driver.write_text(source)
    subprocess.run(['lake', 'env', 'lean', '--run', str(driver),
                    sys.argv[1] if len(sys.argv) > 1 else '6'],
                   cwd=root / 'lean', check=True)
