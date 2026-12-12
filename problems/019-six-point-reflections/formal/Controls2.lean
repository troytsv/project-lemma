import Phys2

namespace ChartControls2

open Finset Phys2

theorem modular_29_8_3 :
    let A := physical (8 : ZMod 29) 3
    A.card = 5 ∧ APFree A ∧ (reflections A).card = 21 := by
  unfold APFree
  decide +kernel

theorem integer_8_3 :
    let A : Finset ℤ := {0, 1, 8, 10, 3}
    A.card = 5 ∧ (∀ a ∈ A, ∀ b ∈ A, ∀ c ∈ A, a + c = 2 * b → a = b) ∧
      ((A ×ˢ A).image (fun q => 2 * q.1 - q.2)).card = 22 := by
  decide +kernel

theorem modular_31_5_21 :
    let A := physical (5 : ZMod 31) 21
    A.card = 5 ∧ APFree A ∧ (reflections A).card = 20 := by
  unfold APFree
  decide +kernel

theorem integer_5_21 :
    let A : Finset ℤ := {0, 1, 5, 7, 21}
    A.card = 5 ∧ (∀ a ∈ A, ∀ b ∈ A, ∀ c ∈ A, a + c = 2 * b → a = b) ∧
      ((A ×ˢ A).image (fun q => 2 * q.1 - q.2)).card = 22 := by
  decide +kernel

theorem false_29_6_9 :
    let A := physical (6 : ZMod 29) 9
    A.card = 5 ∧ APFree A ∧ (reflections A).card = 22 := by
  unfold APFree
  decide +kernel

theorem modular_19_4_9 :
    let A := physical (4 : ZMod 19) 9
    A.card = 5 ∧ APFree A ∧ (reflections A).card = 17 := by
  unfold APFree
  decide +kernel

theorem modular_23_4_9 :
    let A := physical (4 : ZMod 23) 9
    A.card = 5 ∧ APFree A ∧ (reflections A).card = 18 := by
  unfold APFree
  decide +kernel

#print axioms modular_29_8_3
#print axioms integer_8_3
#print axioms modular_31_5_21
#print axioms integer_5_21
#print axioms false_29_6_9
#print axioms modular_19_4_9
#print axioms modular_23_4_9

end ChartControls2
