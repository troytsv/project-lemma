import EightHeadShift
import EightHeadTest
namespace Interval.Eight.Head
open MiddlePass
open Rim hiding ground
noncomputable section
variable {a b i j x y z r : Nat} {P : Board}
set_option maxHeartbeats 1400000

theorem need (lo:31≤a) (odd:a%2=1) (f:Frame a 8 P)
    (absent:∀ x,x<7 → ¬LowTest a 8 P x) (u:r<7) (w:goodAt a 8 off P (k a 8+r)) :
    ∃ b,b<6 ∧ b%2=1 ∧ High a (slide a allPts P) b := by
  have s:EightHeadCore.Range a 8:=⟨by omega,by omega,rfl,odd⟩
  have law:=EightHeadCore.fanRule s
  have win:MiddlePass.High.Win a 8 r P:=⟨f,u,w⟩
  have h:=EightHeadCore.highLaw s law _ f r u w
  obtain ⟨b,l,m,e,v,g⟩:=h.minOdd
  have eq:k a 8=a-7:=by unfold k;omega
  have d':d a 8-1=a-15:=by unfold d;omega
  have first (x) (j:b<x) (y:x≤7) (p:U a P x%2=1) : H a 8 P x%2=0 := by
    by_cases z:x=7
    · subst x;unfold H;rw [pop0 (by intro _ i t;rw [eq] at i;omega)]
    by_cases d:H a 8 P x%2=0
    · exact d
    refine False.elim (absent x (by omega) ⟨p,by omega,.inl ⟨?_,b,j,m,e⟩⟩)
    unfold T;apply pop0
    intro z i t p
    have n:P a:=f.field.2.2 z p a (.inr (by omega)) (by unfold D;omega)
    exact m.2 0 (by omega) n
  have q:=h.farOdd
  obtain ⟨z,ll,rr,p⟩:=popPoint (by omega:pop P (a+k a 8) (a+k a 8+r)≠0)
  obtain ⟨j,rfl⟩:=Nat.exists_eq_add_of_le ll
  have :=v j (by omega) p
  have br:b<r:=by omega
  have small:U a P (b+1)=1 := by
    apply popSingle (by omega) (by omega) m.1
    intro z i t p
    exact Nat.le_antisymm (by omega) (by
      have :=m.le (v:=z-a) (by rwa [show a+(z-a)=z by omega]);omega)
  have right:=first r br (by omega) ((h.test r (by omega)).resolve_right (by rw [pop0 (by intros;omega)];omega))
  have left:=first (b+1) (by omega) (by omega) (by rw [small])
  have live:P (a+k a 8+b) := by
    apply Classical.byContradiction;intro n
    unfold H at left right
    have pre:pop P (a+k a 8) (a+k a 8+(b+1))=0:=by
      apply pop0;intro z i t p
      obtain ⟨j,rfl⟩:=Nat.exists_eq_add_of_le i
      have :=v j (by omega) p
      exact n ((show j=b by omega) ▸ p)
    have d:=Rim.popAdd P (l:=a+k a 8) (j:=a+k a 8+r) (r:=2*a) (by omega) (by omega)
    rw [Rim.popAdd _ (j:=a+k a 8+(b+1)) (by omega) (by omega),pre] at d
    omega
  have single:U a P 7=1:=g br live
  have one (x) (i:b<x) (t:x≤7) : U a P x=1:=by
    have :=monoPop (l:=a) P (by omega:a+(b+1)≤a+x)
    have :=monoPop (l:=a) P (by omega:a+x≤a+7)
    unfold U at small single ⊢;omega
  refine ⟨b,l,e,pair.mpr ⟨?_,?_,?_⟩⟩
  · intro z t
    refine ⟨fun p=>?_,fun e=>e.symm ▸ m.1⟩
    by_cases i:z<7
    · have :=m.le p
      by_cases ne:b=z
      · omega
      have j:=one z (by omega) (by omega)
      have y:=one (z+1) (by omega) (by omega)
      unfold U at j y;rw [←Nat.add_assoc,pop,ite_eq_left (by omega:a≤a+z),bit1 p] at y
      omega
    exact False.elim (h.middle z (by omega) (by omega) p)
  · rw [←eq]
    intro z t
    refine ⟨fun p=>?_,fun e=>e.symm ▸ live⟩
    by_cases j:z<b
    · have :=v z (by omega) p;omega
    by_cases j':b=z
    · omega
    have y:=first z (by omega) (by omega) (by rw [one z (by omega) (by omega)])
    have t:=first (z+1) (by omega) (by omega) (by rw [one (z+1) (by omega) (by omega)])
    unfold H at y t
    rw [Rim.popAdd _ (j:=a+k a 8+(z+1)) (by omega) (by omega),
      popSingle (by omega) (by omega) p (by intros;omega)] at y
    omega
  have j:=EightHeadCore.coveredOdd s win law
  have y:=EightHeadCore.gate (t:=a-15) s win (by omega) (by omega)
  unfold U at j y
  rw [eq,Rim.popAdd _ (j:=a+(a-15)) (by omega) (by omega)] at j
  omega

#print axioms need
end
end Interval.Eight.Head
