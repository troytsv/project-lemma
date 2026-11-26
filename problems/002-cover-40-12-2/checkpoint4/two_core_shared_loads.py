"""Compare a shared-column encoding of the twenty-low relaxation on the first four-double marking."""

from argparse import ArgumentParser
from itertools import combinations
from pathlib import Path
from tempfile import TemporaryDirectory
from time import perf_counter
import json
import subprocess

from two_core_sat import COLUMNS, FIXED, MULTIPLICITY, CNF, excess, validate_witness


class Counters(CNF):
    def clause(self, *lits):
        if any(v is True for v in lits):
            return
        self.clauses.append(tuple(v for v in lits if type(v) is not bool))

    @staticmethod
    def neg(x):
        return not x if type(x) is bool else -x

    @staticmethod
    def threshold(bits, t):
        if t <= 0:
            return True
        return bits[t-1] if t <= len(bits) else False

    def merge(self, a, b, limit, exact=False):
        result = [self.new() for _ in range(min(len(a)+len(b),limit))]
        for i in range(len(a)+1):
            for j in range(min(len(b),len(result)-i)+1):
                if i+j:
                    self.clause(self.neg(self.threshold(a,i)),self.neg(self.threshold(b,j)),result[i+j-1])
                if exact and i+j<len(result):
                    self.clause(self.threshold(a,i+1),self.threshold(b,j+1),-result[i+j])
        return result

    def tree(self, leaves, limit, exact=False):
        if len(leaves)<2:
            return list(leaves)
        k=len(leaves)//2
        return self.merge(self.tree(leaves[:k],limit,exact),self.tree(leaves[k:],limit,exact),limit,exact)


def encoding(light, required=()):
    rows = (*FIXED, *required)
    weights = (*MULTIPLICITY, *(1 for _ in required))
    if len(set(rows)) != len(rows) or any(not 0 < r < 1 << 15 or r.bit_count() != 4 for r in required):
        raise ValueError("required rows must be distinct extra four-block masks")
    target = 20 - sum(weights)
    if target < 1:
        raise ValueError("expected a nonempty residual sample")
    masks=[m for m in range(1<<15) if m.bit_count()==4 and m not in rows
           and all(m&r for r in rows) and sum(w*excess(m,r) for r,w in zip(rows,weights))<=5]
    ids={m:i for i,m in enumerate(masks,1)}
    c=Counters(len(ids))
    total=c.tree(list(ids.values()),target+1,exact=True)
    c.clause(total[target-1])
    c.clause(c.neg(c.threshold(total,target+1)))
    loads={}
    for bit in COLUMNS:
        fixed=sum(w for m,w in zip(rows,weights) if bit&m)
        var=c.tree([v for m,v in ids.items() if m&bit],13-fixed)
        loads[bit]=[True]*fixed+var
        c.clause(c.neg(c.threshold(loads[bit],13)))
        loads[bit]=loads[bit][:12]
    pair={}
    def pair_load(i,j):
        if (i,j) not in pair:
            pair[i,j]=c.merge(loads[i],loads[j],24)
        return pair[i,j]
    # For exactly 20 physical rows, the self-inclusive charge is the
    # sum of four column loads minus 20 whenever the rows intersect.
    for m in (*rows,*ids):
        a,b,f,g=(bit for bit in COLUMNS if m&bit)
        L,R=pair_load(a,b),pair_load(f,g)
        guard=() if m in rows else (-ids[m],)
        for h in range(5,25):
            c.clause(*guard,c.neg(c.threshold(L,h)),c.neg(c.threshold(R,29-h)))
    for m,n in combinations(ids,2):
        if not m&n:c.clause(-ids[m],-ids[n])
    if light:
        for m in (*rows,*ids):
            fixed=sum((m&n).bit_count()==3 for n in rows)
            partners=[ids[n] for n in ids if (m&n).bit_count()==3]
            c.at_most(partners,1-fixed,gate=ids.get(m))
        for m,n in combinations((*rows,*ids),2):
            s=m&n
            if s.bit_count()!=3:continue
            a,b=m^s,n^s
            guard=[-ids[r] for r in (m,n) if r in ids]
            if any(r&a and r&b for r in rows):
                c.clause(*guard)
                continue
            for r,v in ids.items():
                if r&a and r&b:c.clause(*guard,-v)
            cap=2 if m in FIXED[:4] or n in FIXED[:4] else 4
            for col in (a,b):c.clause(*guard,c.neg(c.threshold(loads[col],cap+1)))
    return ids,c


def run(solver,light,seconds,control):
    ids,c=encoding(light)
    if control:
        for m in (106,840,1328,1554,1666,2596,3084,8740,9228,16932,17420):
            c.clause(ids[m])
    with TemporaryDirectory() as tmp:
        f=Path(tmp)/'sample.cnf'
        c.write(f)
        start=perf_counter()
        try:
            p=subprocess.run([solver,'-q',str(f)],capture_output=True,text=True,timeout=seconds)
        except subprocess.TimeoutExpired:
            return dict(light=light,control=control,variables=c.variables,clauses=len(c.clauses),status='timeout',wall=perf_counter()-start)
        report=dict(light=light,control=control,variables=c.variables,clauses=len(c.clauses),code=p.returncode,wall=perf_counter()-start)
        if p.returncode==10:
            model={int(v) for line in p.stdout.splitlines() if line.startswith('v ') for v in line[2:].split()}
            selected=[m for m,v in ids.items() if v in model]
            validate_witness(selected,11,light,light)
            assert len(selected)==11
            report.update(status='sat',witness=selected)
        elif p.returncode==20:report['status']='unsat-without-certificate'
        else:raise RuntimeError((p.stdout+p.stderr)[-2000:])
        return report


if __name__=='__main__':
    ap=ArgumentParser(description=__doc__)
    ap.add_argument('--solver',type=Path,required=True)
    ap.add_argument('--light',action='store_true')
    ap.add_argument('--control',action='store_true',help='fix the eleven-row positive control from the base model')
    ap.add_argument('--seconds',type=float,default=15)
    args=ap.parse_args()
    if not 0<args.seconds<=60:ap.error('choose at most 60 seconds')
    print(json.dumps(run(args.solver.resolve(),args.light,args.seconds,args.control)))
