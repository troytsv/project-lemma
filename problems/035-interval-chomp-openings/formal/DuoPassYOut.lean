import DuoPassYBack
namespace Screen.DuoPass.Y
open Interval Current.Wide.Arch Current.Wide.Arch.CrestPass
open Current.Wide.Arch.Profile Current.Wide.Arch.CrestRead
noncomputable section
variable {a c k m i j x y t s b : Nat} {P Q : Board}
set_option maxRecDepth 5000
set_option maxHeartbeats 1200000

open Screen.Coast Cycle
variable {r z u v : Nat} {W : Board}

open Layers
theorem outer (s : Params a c r m) (h : 10≤m) (w : 3*m≤r) (p : P2 a c m)
    (l : FinalPoint a c) (g : FifthHigh.Tests a c r m) : FanFifth.Outer a c m := by
  intro x a' b d
  have := s.length; have :=s.cm;have :=s.em;have :=bareRange b
  by_cases t : outerMove a m x=3*a+m+2
  · exact EdgeFifth.outer s h w x t a' b d
  by_cases y : 4*a≤x ∧ x<5*a+1
  · exact FifthHigh.outer s h g _ y.1 y.2 a' b d
  unfold active at a'

  by_cases z : x≤3*a+m
  · have d : 3*a<x := by omega
    unfold outerMove at t ⊢;rw [ite_eq_left z] at t ⊢
    by_cases q : x=3*a+2
    · rw [ite_eq_left q,q];exact outerTwo s h w
    rw [ite_eq_right q] at t ⊢
    have j : ¬(x=3*a+1 ∨ (x-3*a)%2=0) := fun p => t (ite_eq_left p)
    rw [ite_eq_right j]
    obtain ⟨i,rfl⟩:=Nat.exists_eq_add_of_le (show 3*a≤x by omega)
    exact back s h w p (by omega) (by omega) (by omega)
  by_cases z' : x=4*a-1
  · subst x;unfold outerMove;rw [ite_eq_right z,ite_eq_left rfl];exact l
  by_cases j : x<4*a
  · unfold outerMove;rw [ite_eq_right z,ite_eq_right z',ite_eq_left j]
    exact outerHigh s h w (by omega) (by omega)
  have eq : x=5*a+1 := by omega
  have mo : outerMove a m x=3*a+3 := by
    unfold outerMove;repeat' (split <;> try omega)
  rw [mo,eq,Layers.swap]
  exact back s h w p (by omega) (by omega) (by omega)

#print axioms outer

end
end Screen.DuoPass.Y

