"""Replay the exact arithmetic for the fixed U(2,4) theorem."""
from pathlib import Path
import subprocess
import sys

if not __debug__:
    raise SystemExit("Do not run this replay in Python optimized mode.")
S=Path(__file__).resolve().parent
commands=(
    ('audit_bulk_constants.py',),
    ('audit_compact_39.py',),
    ('left_effective_margins.py',),
    ('left_transfer_cert.py','6000','--shifted'),
    ('audit_middle_coefficients.py',),
    ('finite_phase_fast.py','384'),
    ('finite_first38.py','385','2999'),
    ('finite_first30.py','3000','5999'),
)
for args in commands:
    print('Checking', *args, flush=True)
    subprocess.run([sys.executable,'-B',*args],cwd=S,check=True)
print('All arithmetic replays succeeded. See README_PROOF.md for the analytic proof.')

