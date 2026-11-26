"""Replay the independent checkpoint evidence using Python's standard library."""
from pathlib import Path
import hashlib,itertools,json,subprocess,sys,tempfile,time
ROOT=Path(__file__).resolve().parent
def invoke(script,*args):
    proc=subprocess.run([sys.executable,"-B",str(ROOT/script),*map(str,args)],capture_output=True,encoding="utf8")
    if proc.returncode:raise RuntimeError(proc.stderr or proc.stdout)
    return proc.stdout
def run():
    print(invoke("family/verify.py").strip())
    got=json.loads(invoke("anchor/check_anchor.py"))
    saved=json.loads((ROOT/"anchor/anchor_cases.json").read_bytes())
    for key in list(got):
        if "cpu" in key.lower():saved.pop(key,None);got.pop(key,None)
    assert saved==got
    print("Independent anchor replay matches saved orbit and rank data.")
    print(invoke("search/verify_plane.py").strip())
    data=json.loads((ROOT/"search/plane-certificate.json").read_bytes())
    def damage(node):
        if node[0]=="dual":
            node[2]=[0]*15;return True
        return any(damage(v) for v in node[1:] if isinstance(v,list) and v and isinstance(v[0],str))
    assert any(damage(tr) for tr in data["cases"].values())
    with tempfile.TemporaryDirectory() as temp:
        corrupt=Path(temp)/"corrupt.json";corrupt.write_text(json.dumps(data))
        p=subprocess.run([sys.executable,"-B",str(ROOT/"search/verify_plane.py"),str(corrupt)],capture_output=True)
        assert p.returncode and b"invalid projective-exterior certificate" in p.stderr
    print("Corrupted integer price certificate rejected.")
    blocks=[set(range(x*8,x*8+8))|set(range(16+4*y,20+4*y)) for x in range(2) for y in range(5)]
    assert all(len(b)==12 for b in blocks)
    assert all(any(i in b and j in b for b in blocks) for i,j in itertools.product(range(16),range(16,36)))
    print("Ten-block auxiliary construction covers all 320 cross pairs.")
if __name__=="__main__":run()
