"""Emit the finite join structure covering the legal Chomp suffix assignments."""
import argparse
from functools import cache
from pathlib import Path


def generate(a, k, g, rows, output):
    width = g+1
    generated = lambda d: d >= 0 and d % a <= d//a*k
    gaps = [i for i in range(1,width) if not generated(i)]
    pred = {v: sum(1<<u for u in gaps if generated(v-u)) for v in gaps}
    domains = {x: sum(1<<i for i in gaps if generated(x+i)) for x in rows}
    ns = f'IntervalChomp.Periodic.Symbolic.Packed{a}K{k}'
    lines = ['import IdealColumns','',f'namespace {ns}',
             'open Columns', 'set_option maxRecDepth 12000',
             'set_option maxHeartbeats 8000000','',
             f'private abbrev rel := Columns.pred {a} {k} {width}',
             f'private def p0 := emptyPack {width}',
             'private theorem v0 : Covers rel 0 p0 := empty rel']
    @cache
    def visit(u):
        if u == 0:
            return 1
        v = u.bit_length()-1
        low,force = u^(1<<v),u&pred[v]
        high = u&~force
        n = visit(low)+visit(high)
        lines.extend([f'private def p{u} := join {force} p{low} p{high}',
                  f'private theorem v{u} : Covers rel {u} p{u} :=',
                  f'  split ({v} : Fin {width}) (by decide) (by decide) (by decide) v{low} v{high}'])
        return n
    for u in sorted(set(domains.values())):
        n = visit(u)
        lines += [f'def pack{u} := p{u}',f'theorem covers{u} : Covers rel {u} pack{u} := v{u}']
        print('carrier',u,'columns',n)
    lines += ['',f'end {ns}','']
    output.write_text('\n'.join(lines),encoding='utf8')
    print('DAG states',visit.cache_info().currsize,'Lean source bytes',output.stat().st_size)


if __name__ == '__main__':
    p = argparse.ArgumentParser(description=__doc__)
    for key in ['a','k','g','start','stop']:
        p.add_argument(key,type=int)
    p.add_argument('output',type=Path)
    args = p.parse_args()
    generate(args.a,args.k,args.g,range(args.start,args.stop),args.output)
