"""Mutate the two independent types. Match only exact negative diagnostics."""
from pathlib import Path
here=Path(__file__).resolve().parents[1]/'formal'
def mutate():
    def prop(filename,name):
        text=(here/filename).read_text(encoding="utf-8")
        return text.split("def "+name+" : Prop :=\n",1)[1].split("\n\n",1)[0]
    original=prop("Expected.lean","Claim")
    archive=prop("Expected.lean","ArchiveShape")
    def one(s,x,y):
        assert s.count(x)==1,x
        return s.replace(x,y)
    for context,s,e in [('physical',original,'2*d'),('archive',archive,'t')]:
        wrong=one(s,'∃ c : ℤ,','∃ c b : ℤ,').replace('signal c t','signal b t')
        yield context,'independent-pair-base',wrong
        swapped=one(one(s,'↔ d ∣ e','↔ dummy ∣ e'),'↔ '+e+' ∣ e','↔ d ∣ e').replace('dummy',e)
        yield context,'swapped-multiples',swapped
        yield context,'wrong-residue',one(s,'Int.ModEq 5 c 3','Int.ModEq 5 c 2')
        yield context,'wrong-quadratic',one(s,'c^2 - 2*c + 2','c^2 - 2*c + 1')
        yield context,'wrong-sign',one(s,'(-1)','1')
        yield context,'drop-start',one(s,'1 ≤ a','2 ≤ a')
        yield context,'first-index-includes-zero',s.replace('m < n','m ≤ n')
        term='(∀ n : ℕ, m < n → Int.ModEq N (original c t (n+e)) (original c t n))'
        yield context,'output-upper-period-only',one(s,term+' ↔ d ∣ e','d ∣ e → '+term)
        yield context,'pair-converse-only',one(s,'↔ '+e+' ∣ e','→ '+e+' ∣ e')
        yield context,'drop-pair-second',one(s,'Int.ModEq N (signal c t (n+e)).2 (signal c t n).2','True')
        yield context,'wrong-product',s.replace('original c t','wrongProduct c t')
        yield context,'wrong-exponent',s.replace('original c t','wrongExponent c t')
    yield 'physical','choose-after-shift',one(one(original,'∃ c : ℤ,','∀ m e : ℕ, 0 < e → ∃ c : ℤ,'),'\n      ∀ m e : ℕ, 0 < e →','')

def module():
    out=['import Lean','import LiftBridge','open Finset','namespace Review021','set_option maxHeartbeats 600000',
      'def wrongProduct (c : ℤ) (t n : ℕ) : ℤ :=',
      '  ∑ k ∈ range n, c ^ exponent t k * ∏ j ∈ Ico k n, (c ^ (t*j) - 1)',
      'def wrongExponent (c : ℤ) (t n : ℕ) : ℤ :=',
      '  ∑ k ∈ range n, c ^ (k+t*Nat.choose (k+1) 2) * ∏ j ∈ Ico (k+1) n, (c ^ (t*j) - 1)']
    errors=[]
    for i,(context,name,body) in enumerate(mutate()):
        test=context+'-'+name
        decl='WrongType'+str(i)
        target='BalaLift.cancellation' if context=='archive' else 'Review021.requested'
        out.extend(['','-- '+test,'def '+decl+' : Prop :=',*body.splitlines()])
        message='different proposition '+test
        errors.append((len(out)+1,message))
        out.extend(['run_cmd Lean.Elab.Command.liftTermElabM do',
                    '  let .thmInfo info ← Lean.getConstInfo '+'\x60\x60'+target,
                    '    | throwError "expected a theorem"',
                    '  unless ← Lean.Meta.withTransparency .all (Lean.Meta.isDefEq info.type (Lean.mkConst '+'\x60\x60'+decl+')) do',
                    '    throwError "'+message+'"'])
    out.append('end Review021')
    return '\n'.join(out)+'\n',errors
