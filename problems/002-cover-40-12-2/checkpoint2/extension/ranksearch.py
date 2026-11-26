"""Completion under a fixed core, preserving minimum rank when shrinking transversals."""
import argparse, json,time,sys,itertools
from pathlib import Path
from collections import Counter
from prove import Extension,add_constraint,FULL
class RankExtension(Extension):
    def run(self):
        masks=[]
        for m in range(1,FULL+1):
            if m.bit_count()<4:continue
            hits=[m&t for t in self.core]
            if not all(0<h.bit_count()<=3 for h in hits):continue
            mandatory=0
            for h in hits:
                if h.bit_count()==1:mandatory|=h
            if m.bit_count()==4 or mandatory==m:masks.append(m)
        masks.sort(key=lambda m:(m.bit_count(),m))
        return self.explore(masks)
def main():
    ap=argparse.ArgumentParser();ap.add_argument("input",type=Path)
    ap.add_argument("output",type=Path);ap.add_argument("--per",type=float,default=8)
    ap.add_argument("--total",type=float,default=40);args=ap.parse_args()
    start=time.process_time();out=[]
    for core in json.loads(args.input.read_bytes()):
        if time.process_time()-start>=args.total:break
        t=time.process_time()
        try:proof,witness=RankExtension(core,min(args.per,start+args.total-t)).run()
        except TimeoutError:proof,witness=None,None
        out.append(dict(core=core,rank=4,proof=proof,witness=witness,cpu=time.process_time()-t))
        if witness:break
    args.output.write_text(json.dumps(out,separators=(",",":")))
    print("cases",len(out),Counter("excluded" if r["proof"] else "witness" if r["witness"] else "timeout" for r in out),time.process_time()-start)
if __name__=="__main__":main()
