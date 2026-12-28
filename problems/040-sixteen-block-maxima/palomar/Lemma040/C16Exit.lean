module

public import Lemma040.C16ExitSpec
public import Lemma040.C16Conclude
public import Lemma040.EightNo

@[expose] public section

namespace Capacity16
set_option autoImplicit false

/-- At equality with 21 dividing k the third alternative suffices.
    No seven-type claim is made on that boundary. -/
theorem price_from_local (step : LocalBound) (k v : Nat)
    (hk : 3 ≤ k) (hv : 24*k ≤ 7*v) (B : Board v) (cover : Cover k B) :
    let a := (4*k-v)/3
    5*v ≤ 15*k+12*a ∨ 4*v ≤ 13*k+4*a ∨ (7*v = 24*k ∧ 21 ∣ k) := by
  by_cases border : 7*v = 24*k ∧ 21 ∣ k
  · exact Or.inr (Or.inr border)
  have large : 41*k ≤ 12*v := by omega
  have h := weighted hk large cover
  have seven := h.geometry hk hv border
  exact (step h hk large seven (fun _ hs => h.min_four hk large hs)).1 hv

/-- The three additional pairs use the second conclusion of LocalBound.
    They lie below the 24/7 window, and (24,82) is exactly at 41/12. -/
theorem absent_from_local (step : LocalBound) (k v : Nat)
    (pair : k = 19 ∧ v = 65 ∨ k = 24 ∧ v = 82 ∨ k = 40 ∧ v = 137) :
    ¬ ∃ B : Board v, Cover k B := by
  rintro ⟨B, cover⟩
  obtain ⟨hk, large, _⟩ := Weighted.literal_test k v pair
  have h := weighted hk large cover
  exact (step h hk large (h.literal pair) (fun _ hs => h.min_four hk large hs)).2 pair

/-- Exact threshold for v distinct point IDs and sixteen indexed blocks
    of capacity k. Empty and coincident blocks are allowed. -/
theorem maximum_from_local (step : LocalBound) (k v : Nat) (hk : 3 ≤ k) :
    (∃ B : Board v, Cover k B) ↔ v ≤ predicted k :=
  maximum_of (price_from_local step) Eight.no_cover
    (absent_from_local step 19 65 (by decide))
    (absent_from_local step 24 82 (by decide))
    (absent_from_local step 40 137 (by decide)) k v hk

end Capacity16
