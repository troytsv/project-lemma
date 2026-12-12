module

public import Mills018.Seeds

@[expose] public section
open Finset

namespace Mills018.Threshold

private theorem seed_meet :
    ∀ a b : Fin 17, ∃ i : Fin 14, Seeds.use a i = true ∧ Seeds.use b i = true := by
  decide

private def smallSeed (r : Fin 21) (a : Fin 17) : ℕ := Seeds.seed r a - Seeds.step a

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem small_seed_fits (r : Fin 21) (hr : 6 ≤ r.val)
    (h10 : r.val ≠ 10) (h14 : r.val ≠ 14) :
    (∑ a, smallSeed r a) = target r.val ∧
      ∀ i : Fin 14, ∑ a ∈ univ.filter (fun a => Seeds.use a i), smallSeed r a ≤ r.val := by
  fin_cases r <;> first | contradiction | decide

-- The incidence masks of the archived La Jolla construction C(32,10,2).
private theorem seed_ten : Admits 10 (target 10) := by
  let mask : Fin 17 → ℕ :=
    ![15,113,897,1170,1316,1608,2244,2328,2594,4562,4660,4776,7181,8360,8724,12610,15361]
  let use (a : Fin 17) (i : Fin 14) : Bool := (mask a).testBit i.val
  let w : Fin 17 → ℕ := ![2,2,2,2,2,2,2,2,2,1,1,1,1,2,2,3,3]
  exact cover_of_types use w (by decide) (by decide) (by decide)

-- The incidence masks of the archived La Jolla construction C(45,14,2).
private theorem seed_fourteen : Admits 14 (target 14) := by
  let mask : Fin 18 → ℕ :=
    ![15,241,786,1348,1414,2760,3106,4644,5144,5272,5297,6401,8488,9729,10260,10892,12354,12674]
  let use (a : Fin 18) (i : Fin 14) : Bool := (mask a).testBit i.val
  let w : Fin 18 → ℕ := ![3,4,3,3,1,4,3,3,1,2,1,3,3,3,3,1,3,1]
  exact cover_of_types use w (by decide) (by decide) (by decide)

/-- The integer formula is attained by an actual covering for every capacity at least six. -/
theorem target_attainable {k : ℕ} (hk : 6 ≤ k) : Admits k (target k) := by
  by_cases h21 : 21 ≤ k
  · exact Seeds.attainable k h21
  by_cases h10 : k = 10
  · subst k
    exact seed_ten
  by_cases h14 : k = 14
  · subst k
    exact seed_fourteen
  let r : Fin 21 := ⟨k, by omega⟩
  have fit := small_seed_fits r hk h10 h14
  exact cover_of_types Seeds.use (smallSeed r) fit.1 fit.2 seed_meet

end Mills018.Threshold
