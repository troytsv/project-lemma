import EightHeadSpec
import MiddlePassSpec
namespace Interval.Eight.Head
open MiddlePass
open Rim hiding ground
noncomputable section
variable {a b i j x y z r : Nat} {P : Board}
set_option maxHeartbeats 1400000

theorem shift (a l u:Nat) (P : Board) :
    pop (slide a allPts P) l u = pop P (a+l) (a+u) := by
  induction u with
  | zero => rw [pop, pop0 (by intros;omega)]
  | succ n ih =>
    have d: bit (slide a allPts P) n=bit P (a+n) := by
      by_cases v:P (a+n)
      · rw [bit1 (show slide a allPts P n from ⟨trivial,v⟩),bit1 v]
      rw [bit0 (show ¬slide a allPts P n from fun h=>v h.2),bit0 v]
    rw [pop,ih,Nat.add_succ,pop,d]
    split <;> split <;> omega

theorem reads (lo:31≤a) :
    Low a (slide a allPts P) x ↔ LowTest a 8 P x := by
  unfold Low LowTest U H T MinB k
  rw [shift,shift,shift]
  simp only [slide,allPts,true_and,Nat.add_zero,←Nat.add_assoc,show a-7=a+1-8 by omega,
    show a+a=2*a by omega,show a+(a-1)=2*a-1 by omega]

theorem pair :
    High a (slide a allPts P) b ↔
      (∀ j,j<a-15 → (P (a+j) ↔ j=b)) ∧
      (∀ j,j<7 → (P (a+(a-7)+j) ↔ j=b)) ∧
      pop P (a+(a-15)) (a+(a-7))%2=0 := by
  unfold High
  rw [shift]
  simp only [slide,allPts,true_and,←Nat.add_assoc]
end
end Interval.Eight.Head
