import EightHeadNextBase
namespace Interval.Eight.Next
open Rim
noncomputable section
variable {a b i j l n u x y z e m r t : Nat} {P Q : Board}
set_option maxHeartbeats 1600000

open Cube

def site (a i:Nat) := if i<7 then i else a-7+(i-2)

theorem viewSite (lo:31≤a) (v:View a (slide a allPts P) m) (u:i<9) :
    View a (slide a allPts (cut a 8 P (site a i))) (clear (shape i) m 19) := by
  unfold site shape
  split
  · exact view_low lo v (by omega)
  exact view_high lo v (by omega) (by omega)

theorem siteHit (lo:31≤a) (s:Stage a P) (v:View a (slide a allPts P) m) (step:Step a P)
    (u:i<9) (p:P (site a i)) :
    Loss a 8 (Fedge a) (cut a 8 P (site a i)) ↔
      (change (east a P) (pop P 0 a) i).testBit m := by
  have t:site a i<a:=by unfold site;split <;> omega
  have d:=dPop (a:=a) (c:=8) (by omega) (Nat.zero_le _) t p
  have e:east a (cut a 8 P (site a i))=(if i<7 then 0 else east a P):=by
    unfold site;split
    · exact east_low lo (by omega)
    exact east_high lo (by omega) (by omega)
  rw [step _ p (Stage.cut lo s (by unfold site;split <;> omega)) (viewSite lo v u),
    changed v.small,ledger_eq (congrArg (·%2) e) (by omega :
       pop (cut a 8 P (site a i)) 0 a%2=(pop P 0 a+1)%2)]

theorem active (lo:31≤a) (s:Stage a P) (v:View a (slide a allPts P) m) (u:i<9)
    (w:(act (east a P) i).testBit m) : P (site a i) := by
  have tn:track a (site a i):=by unfold track hole site;split <;> omega
  unfold act at w
  split at w
  · rename_i h
    obtain ⟨z,l,r,p⟩:=popPoint (Nat.ne_of_gt h.2)
    exact s.f.2.2 z p _ tn (by unfold site D;rw [ite_eq_left h.1];omega)
  rw [some_eq] at w
  obtain ⟨j,t,b⟩:=w
  split at b
  · simp at b
  rename_i rem
  have p:=(bit_iff v j t).mp b
  refine s.f.2.2 _ p _ tn (Classical.byContradiction fun k=>rem ?_)
  have vc:=viewSite lo v u
  exact ((clear_bit _ _ _ _).mp ((vc.read _ t).mpr ⟨trivial,p,k⟩)).2.resolve_left (by omega)

theorem inactive (v:View a (slide a allPts P) m) (w:¬(act e i).testBit m) :
    (change e n i).testBit m ↔ (ledger e (n+1)).testBit m := by
  unfold act at w
  split at w
  · exact False.elim (w (sky_ok v.small))
  rename_i h
  have c:clear (shape i) m 19=m:=by
    apply Nat.eq_of_testBit_eq;intro j
    apply Bool.eq_iff_iff.mpr
    rw [clear_bit]
    refine and_iff_left_of_imp ?_
    intro b
    by_cases d:19≤j
    · exact .inl d
    refine .inr (Classical.byContradiction fun r=>w ((some_eq _ _ _).mpr ⟨j,by omega,?_⟩))
    rw [ite_eq_right r,topBit,plane_ok _ _ _ (by omega),Bool.and_eq_true,decide_eq_true_eq]
    exact ⟨v.small,b⟩
  rw [changed v.small,c,show (if i<7 then 0 else e)=e by split <;> omega]

#print axioms active
end
end Interval.Eight.Next
