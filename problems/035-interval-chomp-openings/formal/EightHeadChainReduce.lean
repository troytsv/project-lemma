import EightHeadChainCheck
namespace Interval.Eight.Chain
open Cube
noncomputable section
variable {a b d e f g h i j k l m n p r t u w x y z : Nat} {P Q : Board}
set_option maxHeartbeats 1800000
set_option maxRecDepth 100000

theorem old_eq {g:Nat} (l:e=i ∨ 3≤e ∧ 3≤i ∧ e%2=i%2)
    (r:f%2=j%2) : terminal g e f=terminal g i j := by
  unfold terminal;split
  · exact Cube.Head.stable (by omega) r
  exact Cube.Next.stable l r

theorem table_eq {g:Nat} (l:e=i ∨ 3≤e ∧ 3≤i ∧ e%2=i%2)
    (r:f%2=j%2) (v:k%2=n%2) (w:t%2=u%2) : table g e f k t=table g i j n u := by
  unfold table
  simp only [show (e=1)=(i=1) from propext (by omega),show (e=2)=(i=2) from propext (by omega),
    show (e+f)%2=(i+j)%2 by omega,r,v,w]

theorem checked (hg:g=3∨g=4) (u2:u<2) (h:u<e):test g e f u=true:=by
  let i:=if e<4 then e else 4+e%2
  have t:e=i ∨ 4≤e ∧ 4≤i ∧ e%2=i%2:=by unfold i;split <;>omega
  have d:=small ⟨g-3,by omega⟩ ⟨i-1,by unfold i;split <;>omega⟩
    ⟨f%2,by omega⟩ ⟨u,u2⟩ (by dsimp;omega)
  simp only [show g-3+3=g by omega,show i-1+1=i by omega] at d
  have a:e=i ∨ 3≤e ∧ 3≤i ∧ e%2=i%2:=by omega
  have b:e-1=i-1 ∨ 3≤e-1 ∧ 3≤i-1 ∧ (e-1)%2=(i-1)%2:=by omega
  have c:f%2=f%2%2:=by omega
  have q:(f+1)%2=(f%2+1)%2:=by omega
  unfold test law danger prior price turn missing
  simp only [old_eq a c,old_eq a q,old_eq b c,table_eq a c rfl rfl,
    table_eq b c rfl rfl,table_eq a q rfl rfl,
    show (u+1<e)=(u+1<i) from propext (by omega),
    show (4≤e)=(4≤i) from propext (by omega),show (e+f)%2=(i+f%2)%2 by omega]
  unfold test law danger prior price turn missing at d
  simpa only [eq_self] using d
end
end Interval.Eight.Chain
