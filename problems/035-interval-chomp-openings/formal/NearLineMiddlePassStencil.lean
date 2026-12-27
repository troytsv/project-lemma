import NearLineMiddlePassMasks
namespace NearPass.Table
open Interval Band
noncomputable section
variable {a c x y i j t : Nat} {P Q : Board}
set_option maxHeartbeats 1300000

open Name Token
variable {n m : Name}

variable {b : Bool}

theorem stamping (s : NearRim.Size a c) (f : After a c b P)
    (l : 3*a-3≤x) (r : x≤3*a) :
    marks a c (cut a c P x) =
      ⟨decide (x≠3*a-3),(!b) && decide (x≠3*a-2),decide (x≠3*a-1),
       b && decide (x≠3*a),true,(read a P 0 && decide (x≠3*a-3)),
       (read a P 1 && decide (x≠3*a-3 ∧ x≠3*a-2))⟩ := by
  have := s.width;have := s.offset
  have e : move a b=3*a ∨ move a b=3*a-2 := by unfold move;split <;> omega
  have t : (marks a c P).z=true ∧ (marks a c P).x=true ∧ (marks a c P).p=true := by
    simp only [marks,decide_eq_true_eq]
    exact ⟨afterRange s f (by omega) (by omega) (by omega),afterRange s f (by omega) (by omega) (by omega),
      afterRange s f (by omega) (by omega) (by omega)⟩
  have w : (marks a c P).y=(!b) ∧ (marks a c P).o=b := by
    cases b <;> simp [marks,f.base _ (by omega : 3*a-2<4*a-3),f.base _ (by omega : 3*a<4*a-3),
      move,cut,D,NearRim.first,Interval.hole] <;> omega
  have j : (marks a c P).j=read a P 0 := rfl
  have k : (marks a c P).k=read a P 1 := by
    apply Bool.eq_iff_iff.mpr
    rw [read_true,show point a 1=4*a-2 by unfold point;split <;> omega]
    simp [marks]
  rw [inkEq s l]
  unfold ink
  simp only [t.1,t.2.1,t.2.2,w.1,w.2,j,k,Bool.true_and,
    decide_eq_true (show x≠3*a+(c-2) by omega)]
  simp [show x≠4*a-3 by omega,show x≠4*a-2 by omega]

theorem stamp (s : NearRim.Size a c) (f : After a c b P) (l : 3*a-3≤x) (r : x≤3*a)
    (d : x≠move a b) (t : marks a c (cut a c P x)=flags n) :
    State a c n (cut a c P x) := by
  have := s.width;have := s.offset
  have v := afterZone s f
  refine ⟨v.toFrame.keep (by omega),fun _ j k=>NearRim.survives (v.C _ j k) (by omega) (by omega),
    fun _ j k _=>NearRim.survives (v.fourth _ j k) (by omega) (by omega),?_,?_,t⟩
  · intro p
    have h := f.clip _ p.1; have j := p.2
    cases b <;> simp [D,move] at * <;> omega
  intro i p
  have h := f.clip _ p.1;have k := p.2
  cases b <;> simp [D,move] at * <;> omega

end
end NearPass.Table
