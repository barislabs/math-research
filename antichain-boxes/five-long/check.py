"""Regenerate and authenticate both grids in a fresh directory."""
from pathlib import Path
import subprocess
import sys
import tempfile

if not __debug__:
    raise SystemExit('run without optimisation')

here = Path(__file__).resolve().parent
with tempfile.TemporaryDirectory() as work:
    for script in ('newton-five.py', 'check-tables.py'):
        subprocess.run([sys.executable, '-B', str(here / script)], cwd=work, check=True)
