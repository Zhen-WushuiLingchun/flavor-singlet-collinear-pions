"""Check two finite illustrations from the existing source/current dictionary.

No frozen computation is rerun. Wolfram and SymPy evaluate the same explicit
formulas; agreement is CROSS_CAS_CHECKED, not an independent physical proof.
"""
from pathlib import Path
import argparse
import hashlib
import json
import shutil
import subprocess
import sympy as sp

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[2]

def sha(p): return hashlib.sha256(p.read_bytes()).hexdigest()

ap = argparse.ArgumentParser(description=__doc__)
ap.add_argument('--out', required=True, type=Path)
ap.add_argument('--wolfram', default=None)
ap.add_argument('--sympy-only', action='store_true')
args = ap.parse_args()
assert __debug__
out = args.out.resolve()
out.mkdir(parents=True, exist_ok=False)
t = sp.symbols('t1:7')
a, b, c = sp.symbols('sij sik sjk')
v6 = -sum(sp.prod(t[(i+j)%6] for j in range(4)) for i in range(6))/12
w6 = sp.prod(t[::2])*sum(t[1::2])/12
pieces = []
for i in (1,3,5):
    block = {(i+j)%6 for j in range(3)}
    pieces.append(sum(t[j] for j in block)*sp.prod(t[j] for j in range(6) if j not in block)/12)
expected, actual = sp.expand(w6-v6), sp.expand(sum(pieces))
encode = lambda p: sorted([[list(m),str(co)] for m,co in sp.Poly(p,*t).terms()])
sym = {
    'engine':'SymPy', 'version':sp.__version__,
    'current_residual':str(sp.cancel(-(a+c)/(a+b+c)-(b/(a+b+c)-1))),
    'six_pion_residual':str(sp.expand(expected-actual)),
    'wrong_current_sign_residual':str(sp.cancel(-(a+c)/(a+b+c)-(b/(a+b+c)+1))),
    'wrong_exchange_sign_detected':sp.expand(expected+actual) != 0,
    'contact_difference_coefficients':encode(expected),
    'current_local_pieces_coefficients':encode(actual),
}
(out/'sympy.json').write_text(json.dumps(sym,indent=2)+'\n',encoding='utf-8')

if args.sympy_only:
    print(json.dumps({'status':'SYMPY_EXACT_EXAMPLES_RECONSTRUCTED','exact_payload':sym}))
    raise SystemExit(0)
exe = args.wolfram or shutil.which('wolframscript')
assert exe, 'Native WolframScript unavailable'
cp = subprocess.run([exe,'-local','-file',str(HERE/'check_example.wl')],cwd=ROOT,capture_output=True)
(out/'wolfram.stdout.txt').write_bytes(cp.stdout)
(out/'wolfram.stderr.txt').write_bytes(cp.stderr)
assert cp.returncode == 0, 'Native Wolfram failed; retained actual logs'
native = json.loads(cp.stdout.decode('utf-8-sig'))
keys = ['current_residual','six_pion_residual','wrong_current_sign_residual',
        'wrong_exchange_sign_detected','contact_difference_coefficients','current_local_pieces_coefficients']
assert all(sym[k] == native[k] for k in keys)
assert sym['current_residual'] == sym['six_pion_residual'] == '0'
assert sym['wrong_current_sign_residual'] == '-2' and sym['wrong_exchange_sign_detected']
report = {
    'status':'CROSS_CAS_CHECKED','run_id':out.name,'native_exit':cp.returncode,
    'sympy_version':sp.__version__,'wolfram_version':native['version'],
    'script_sha256':{p.name:sha(p) for p in [Path(__file__),HERE/'check_example.wl']},
    'compared_fields':keys,'contact_difference_monomials':len(sym['contact_difference_coefficients']),
    'exact_payload':{k:sym[k] for k in keys},
    'claim_ceiling':'Specialization of the existing current dictionary and six-pion contact/exchange bookkeeping; no new all-n claim',
    'existing_Lean_and_CAS_replayed':False,
}
(out/'comparison.json').write_text(json.dumps(report,indent=2)+'\n',encoding='utf-8')
print(json.dumps(report))
