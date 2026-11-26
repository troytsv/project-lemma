"""Valid inequalities on the actual residual four-types (never on shrunken larger types)."""
from itertools import combinations
def generate(small,x,fixed,existing):
    active=[i for i in range(len(small)) if x[i]>1e-5]
    spare=[5-sum((m&t).bit_count()-1 for t in fixed) for m in small]
    def incompatible(i,j):
        common=(small[i]&small[j]).bit_count()
        return common==0 or common-1>min(spare[i],spare[j])
    ranked=sorted(active,key=lambda j:-x[j])
    cuts={}
    for i in active:
        group=[i]
        for j in ranked:
            if j!=i and all(incompatible(k,j) for k in group):group.append(j)
        if len(group)>1:
            key=tuple(sorted(small[j] for j in group))
            row=("clique",key)
            if row not in existing:
                cuts[row]=sum(x[j] for j in group)-1
        if x[i]<.08:continue
        group=[j for j in ranked if j!=i and x[j]+x[i]>1.00001 and (small[j]&small[i]).bit_count()>=2]
        if group:
            weights=[(small[j]&small[i]).bit_count()-1 for j in group]
            rhs=sum(weights);big=rhs-spare[i]
            row=("surplus",small[i],tuple(sorted(small[j] for j in group)))
            if big>0 and row not in existing:
                cuts[row]=big*x[i]+sum(x[j]*w for w,j in zip(weights,group))-rhs
    return [r for r,v in sorted(cuts.items(),key=lambda kv:-kv[1])[:18] if v>1e-5]
def coefficients(cut,small,fixed):
    if cut[0]=="clique":return [int(m in cut[1]) for m in small],1
    _,a,js=cut
    rhs=sum((a&b).bit_count()-1 for b in js);spare=5-sum((t&a).bit_count()-1 for t in fixed)
    return [rhs-spare if m==a else (a&m).bit_count()-1 if m in js else 0 for m in small],rhs
