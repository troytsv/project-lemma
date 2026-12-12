import ChartPhysical

namespace ChartControls

open Finset ChartPhys

theorem modular_29_7_10 :
    let A := physical (7 : ZMod 29) 10
    A.card = 5 ∧ APFree A ∧ (reflections A).card = 21 := by
  unfold APFree
  decide +kernel

theorem integer_7_10 :
    let A : Finset ℤ := {0,1,3,7,10}
    A.card = 5 ∧ (∀ a ∈ A, ∀ b ∈ A, ∀ c ∈ A, a+c = 2*b → a = b) ∧
      ((A ×ˢ A).image (fun q => 2*q.1-q.2)).card = 22 := by
  decide +kernel

theorem modular_29_8_9 :
    let A := physical (8 : ZMod 29) 9
    A.card = 5 ∧ APFree A ∧ (reflections A).card = 22 := by
  unfold APFree
  decide +kernel

theorem modular_31_7_12 :
    let A := physical (7 : ZMod 31) 12
    A.card = 5 ∧ APFree A ∧ (reflections A).card = 20 := by
  unfold APFree
  decide +kernel

#print axioms modular_29_7_10
#print axioms integer_7_10
#print axioms modular_29_8_9
#print axioms modular_31_7_12

end ChartControls
