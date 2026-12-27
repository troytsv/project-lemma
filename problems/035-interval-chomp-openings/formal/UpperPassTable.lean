import UpperPassStart
namespace UpperPass
open Interval Rim Rim.Fans
noncomputable section
variable {a c k m x y z i j l r e t u v : Nat} {P Q : Board}

open CheckGame Five

theorem port (hu : u<8) (hv : v<64) (cl : Five.closed u v) (l : i<5) :
    Known labels (child u v i) := by
  have e := List.all_eq_true.mp ports u (List.mem_range.mpr hu)
  have k := List.all_eq_true.mp e v (List.mem_range.mpr hv)
  simp only [test,cl,Bool.not_true,Bool.false_or,Bool.and_eq_true,beq_iff_eq] at k
  have sub := List.all_eq_true.mp k.1 i (List.mem_range.mpr l)
  simpa [Known] using sub

theorem Input.five (s : Input a c k m P) (f : Pass a c) (l : i<5) :
    Lose a c (cut a c P (a+k+i)) ↔ label labels (child (front (board a c k P)) (back a (board a c k P)) i)=1 := by
  have := s.s.arith
  have v : slot a k m i (a+k+i) := by unfold slot; omega
  have p := s.wholeB (a+k+i) (by omega) (by omega)
  have b := s.code.delete s.s v p ((s.code.read v (by omega)).mpr p)
  have z : Band a c k m (cut a c P (a+k+i)) := by
    rw [Nat.add_assoc]
    exact s.after (by omega) (by omega)
  exact gameCode z f b (port (frontBound _) (backBound ..) s.closes l)

theorem Input.fiveAny (s : Input a c k m P) (f : Pass a c) :
    (∃ i, i<5 ∧ Lose a c (cut a c P (a+k+i))) ↔
      ¬Five.small (front (board a c k P)) (back a (board a c k P)) := by
  rw [←reduces (frontBound _) (backBound ..) s.closes checked]
  constructor
  · rintro ⟨i,h,p⟩ all
    exact all i h ((s.five f h).mp p)
  intro n
  apply Classical.byContradiction
  intro b
  exact n fun i h l => b ⟨i,h,(s.five f h).mpr l⟩

#print axioms Input.fiveAny

end
end UpperPass
