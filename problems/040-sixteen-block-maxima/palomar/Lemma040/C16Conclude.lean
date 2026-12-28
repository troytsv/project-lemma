module

public import Lemma040.C16Sizes
public import Lemma040.C16Restrict
public import Lemma040.C16Double
public import Lemma040.C16Ten

@[expose] public section

namespace Capacity16
set_option autoImplicit false

/-- Every smaller population is attained unconditionally. -/
theorem attain (k v : Nat) (hk : 3 ≤ k) (hv : v ≤ predicted k) :
    ∃ B : Board v, Cover k B := by
  obtain ⟨B, hB⟩ := lower k hk
  exact restrict_cover hv B hB

/-- Conditional reduction on the actual sixteen indexed blocks. The first input
    is geometric and the last four are individual nonexistence statements.
    None is asserted here. -/
theorem maximum_of
    (geometry : ∀ (k v : Nat), 3 ≤ k → 7*v ≥ 24*k → ∀ B : Board v, Cover k B →
      let a := (4*k-v)/3
      5*v ≤ 15*k+12*a ∨ 4*v ≤ 13*k+4*a ∨ (7*v = 24*k ∧ 21 ∣ k))
    (eight : ¬ ∃ B : Board 27, Cover 8 B)
    (nineteen : ¬ ∃ B : Board 65, Cover 19 B)
    (twentyFour : ¬ ∃ B : Board 82, Cover 24 B)
    (forty : ¬ ∃ B : Board 137, Cover 40 B) :
    ∀ k v : Nat, 3 ≤ k → ((∃ B : Board v, Cover k B) ↔ v ≤ predicted k) := by
  have exclude : ∀ k w : Nat, 3 ≤ k → w = predicted k + 1 →
      ∀ B : Board w, ¬ Cover k B := by
    intro k w hk hw B hB
    have small := cut hk hw (fun h => geometry k w hk h B hB)
    rcases small with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
        ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact no_ten B hB
    · exact eight ⟨B, hB⟩
    · exact twentyFour ⟨duplicate B, duplicate_cover B hB⟩
    · exact nineteen ⟨B, hB⟩
    · exact twentyFour ⟨B, hB⟩
    · exact forty ⟨B, hB⟩
  intro k v hk
  refine ⟨?_, attain k v hk⟩
  rintro ⟨B, hB⟩
  by_contra higher
  obtain ⟨C, hC⟩ := restrict_cover (show predicted k + 1 ≤ v by omega) B hB
  exact exclude k _ hk rfl C hC

end Capacity16
