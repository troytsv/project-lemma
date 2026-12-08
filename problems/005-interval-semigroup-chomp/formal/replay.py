"""Regenerate certificate modules and check each game against its independent exact contract."""
import argparse
import gzip
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
from tempfile import TemporaryDirectory
import time

from certificates import generate_case

SOURCE = Path(__file__).resolve().parent
BASE = ("Chomp", "Specification", "Strategy", "Frontier", "FiniteVerdict",
        "LegalSuffix", "Symbolic", "PhysicalSymbolic", "Semantic", "IdealColumns", "FastChomp")
FORBIDDEN = re.compile(r"\b(?:sorry|admit|axiom|unsafe|native_decide|ofReduceBool)\b")


def clean_replay(lean, out, selected, data_path, gate):
    upstream = [str(Path(p).resolve()) for p in os.environ.get("LEAN_PATH","").split(os.pathsep) if p]
    # Only the disposable build supplies Problem 005 modules.
    for p in upstream:
        if any((Path(p)/(name+".olean")).exists() for name in ("Chomp","IdealColumns","Game14K8")):
            raise ValueError(f"remove the previous Problem 005 build from LEAN_PATH: {p}")
    env = dict(os.environ, LEAN_PATH=os.pathsep.join([str(out), *upstream]))
    cmd = [lean,"-j1","-DwarningAsError=true"]
    def compile_module(name):
        src=out/(name+".lean")
        text=src.read_text(encoding="utf-8-sig")
        if FORBIDDEN.search(text):
            raise ValueError("forbidden proof token in "+name)
        start=time.monotonic()
        subprocess.run([*cmd,"-o",name+".olean",src.name],cwd=out,env=env,check=True)
        print(f"verified {name} in {time.monotonic()-start:.2f}s", flush=True)
    for m in BASE:
        shutil.copyfile(SOURCE/(m+".lean"),out/(m+".lean"))
        compile_module(m)
    sys.path.insert(0, str(SOURCE.parents[2] / "tools/skills/project-lemma-publication/scripts"))
    from referee import audit_modules, check_contract_file, run_lean
    from referee_statements import check_statement

    audit_modules({m: out / (m + ".lean") for m in BASE}, cmd, build_dir=out, env=env)
    statement, _, _ = check_statement(SOURCE.parent)
    run_lean(cmd, statement.read_text(encoding="utf-8"), env=env)
    roster=json.loads((data_path/"manifest.json").read_bytes())
    inventory=json.loads((SOURCE/"theorem-contracts.json").read_bytes())
    keys={(entry["a"],entry["k"]) for entry in roster}
    if len(keys)!=22 or len(roster)!=22:
        raise ValueError("expected 22 different physical games")
    if len(inventory["claims"])!=44 or len(set(inventory["imports"]))!=22:
        raise ValueError("expected a physical and an independent game contract for all 22 games")
    if selected and not selected<=keys:
        raise ValueError("unknown game requested")
    counts={"games":0,"contracts":0,"rejected":0}
    for entry in roster:
        a,k=entry["a"],entry["k"]
        if selected and (a,k) not in selected:
            continue
        zipped=(data_path/entry["name"]).read_bytes()
        raw=gzip.decompress(zipped)
        if (hashlib.sha256(zipped).hexdigest(),hashlib.sha256(raw).hexdigest())!=(entry["gzip_sha256"],entry["raw_sha256"]):
            raise ValueError(f"input digest mismatch for {a},{k}")
        data=json.loads(raw)
        if (a,k,entry["winning_opening"],entry["repeat"])!=(data["a"],data["k"],data["early"],data["repeat"]):
            raise ValueError("wrong game, opening or periodic window")
        modules,_=generate_case(data,out)
        for m in modules:
            compile_module(m)
        audit_modules({m: out / (m + ".lean") for m in modules}, cmd, build_dir=out, env=env)
        name=modules[-1]
        prefix=f"IntervalChomp.Periodic.Symbolic.{name}."
        claims=[c for c in inventory["claims"] if c["theorem"].startswith(prefix)]
        if name not in inventory["imports"] or len(claims)!=2:
            raise ValueError(f"missing exact claims for {name}")
        contract_path=out/"contract.json"
        contract_path.write_text(json.dumps({"imports":[name],"claims":claims},ensure_ascii=False),encoding="utf8")
        audit=[sys.executable,"-B",str(gate),str(contract_path),"--",lean,"-j1"]
        subprocess.run(audit,cwd=out,env=env,check=True)
        check_contract_file(SOURCE.parent, cmd, env=env, only_module=name)
        # Test both kinds of verdict when running the full set.
        if (a,k) in {(7,3),(14,8)}:
            original=next(c for c in claims if c["theorem"].endswith(".verdict"))
            head, number=original["type"].rsplit(" ",1)
            bad=dict(original,type=head+" "+str(int(number)+1))
            contract_path.write_text(json.dumps({"imports":[name],"claims":[bad]}),encoding="utf8")
            trial=subprocess.run(audit,cwd=out,env=env,capture_output=True,text=True)
            if trial.returncode!=1 or f"{bad['theorem']} does not have the independently specified proposition" not in trial.stderr+trial.stdout:
                raise ValueError(f"incorrect negative-control result for {name}")
            print("Rejected altered claim:",bad["type"],flush=True)
            counts["rejected"]+=1
        counts["games"]+=1
        counts["contracts"]+=len(claims)
        print(f"COMPLETE {a},{k}",flush=True)
    print(json.dumps(counts),flush=True)
    return counts


def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("--lean",default=None)
    p.add_argument("--data",type=Path,default=SOURCE.parent/"data")
    p.add_argument("--gate",type=Path,default=SOURCE.parents[2]/"tools/skills/project-lemma-publication/scripts/formal_gate.py")
    p.add_argument("--games",nargs="+",metavar="A,K")
    args=p.parse_args()
    lean=str(Path(args.lean).resolve()) if args.lean else shutil.which("lean")
    if not lean or "version 4.36.0," not in subprocess.check_output([lean,"--version"],text=True):
        p.error("run under the pinned Lean 4.36.0 environment")
    games={tuple(map(int,c.split(","))) for c in args.games or []}
    with TemporaryDirectory(prefix="chomp005-") as temp:
        clean_replay(lean,Path(temp),games,args.data.resolve(),args.gate.resolve())

if __name__=="__main__":
    main()
