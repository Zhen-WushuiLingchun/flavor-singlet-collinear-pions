"""Recreate the frozen check_12 inputs, then evaluate both residue factors in Wolfram."""
from datetime import datetime, timezone
import hashlib
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys

here = Path(__file__).resolve().parent
frozen = here / "frozen/batch3"
original = frozen / "check_12_residues.py"
reference = frozen / "check_12_residues_full.json"
sha = lambda f: hashlib.sha256(f.read_bytes()).hexdigest()
work = Path(sys.argv[1]).resolve()
work.mkdir()
rows = []
def save_inputs(tables, vectors):
    for rec in tables + vectors:
        s0 = rec["_series"][0]
        def pair(a,b):
            if a==b:
                return [0,1]
            s = s0[min(a,b),max(a,b)]
            return [s.numerator, s.denominator]
        n = rec["n"]
        rows.append(dict(n=n,W=rec["W"],I=rec["I"],anchors=[rec["i"],rec["j"]],
            twiceGram=[[pair(a,b) for b in range(1,n)] for a in range(1,n)],
            exact=[rec["ym_value"],rec["nlsm_value"]],kind=rec["tag"]))
    (work/"residue-inputs.json").write_text(json.dumps(rows,indent=2)+"\n")

script = original.read_text(encoding="utf-8")
ins = "for c in cases + vec_cases:\n"
assert script.count(ins) == 1
script = script.replace(ins,"save_inputs(cases, vec_cases)\n" + ins)
sys.path.insert(0, str(frozen))
sys.argv = [str(original), "full"]
os.chdir(work)
try:
    exec(compile(script,str(original),"exec"),dict(save_inputs=save_inputs,__name__="__main__"))
except SystemExit as end:
    if end.code not in (None,0):
        raise
record=json.loads(reference.read_bytes())
for key in ("table_cases","vector_cases"):
    assert json.loads((work/reference.name).read_bytes())[key] == record[key]
assert len(rows) == sum(len(record[k]) for k in ("table_cases","vector_cases"))
wl = (here/"wolfram/original-residues.wls").read_text(encoding="utf-8")
key = 'g=s["twiceGram"]/2'
assert wl.count(key)==1
wl = wl.replace(key,'g=Map[(Rational@@#)&,s["twiceGram"],{2}]/2')
(work/"residues.wls").write_text(wl, encoding="utf-8")
cmd = [shutil.which("wolframscript"),"-file","residues.wls"]
with (work/"stdout").open("wb") as stdout, (work/"stderr").open("wb") as stderr:
    status=subprocess.run(cmd,cwd=work,stdout=stdout,stderr=stderr)
sources={p.name:sha(p) for p in (original,frozen/"b3_lib.py",reference,work/"residues.wls",work/"residue-inputs.json")}
result={"exit_code":status.returncode,"hashes":sources,"expected_cases":len(rows)}
(work/"run.json").write_text(json.dumps(result,indent=2)+"\n")
status.check_returncode()
data=json.loads((work/"stdout").read_bytes())
assert data["pass"] and len(data["rows"])==len(rows)
for r, computed in zip(rows,data["rows"],strict=True):
    assert r["exact"]==computed["value"]==computed["lowerProduct"]
    assert computed["secondDifference"]==[0,0] and computed["difference"]==0
result.update(version=data["version"], nonzero=sum(r["exact"][0]!="0" for r in rows),
              paired_exact_values=data["rows"])
(work/"comparison.json").write_text(json.dumps(result,indent=2)+"\n")
print(work,len(rows),result["nonzero"],flush=True)
