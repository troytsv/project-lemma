module

public import Lemma040.PTTrial
public import Lemma040.PTLeft
public import Lemma040.PTRight
public import Lemma040.PTRest

@[expose] public section

namespace Capacity16.Pencil7.Branch
set_option autoImplicit false
set_option maxHeartbeats 1800000

/-- Every prescribed pair of indices has a verified tree. The triangle
    has eight choices and each remaining record has just one. -/
theorem covered {r i : Nat} (hr : r < 16) (hi : i < (if r = 0 then 8 else 1)) :
    ∃ t : Tree, valid t (seedHit r i) (seedBan r i) = true := by
  by_cases h : r = 0
  · subst r
    have casesI : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 := by
      change i < 8 at hi
      omega
    rcases casesI with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact ⟨cert00_0,cert00_0_ok⟩
    · exact ⟨cert00_1,cert00_1_ok⟩
    · exact ⟨cert00_2,cert00_2_ok⟩
    · exact ⟨cert00_3,cert00_3_ok⟩
    · exact ⟨cert00_4,cert00_4_ok⟩
    · exact ⟨cert00_5,cert00_5_ok⟩
    · exact ⟨cert00_6,cert00_6_ok⟩
    · exact ⟨cert00_7,cert00_7_ok⟩
  · rw [ite_eq_right h] at hi
    have zero : i = 0 := by omega
    subst i
    have casesR : r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 ∨ r = 5 ∨ r = 6 ∨ r = 7 ∨ r = 8 ∨ r = 9 ∨ r = 10 ∨ r = 11 ∨ r = 12 ∨ r = 13 ∨ r = 14 ∨ r = 15 := by
      omega
    rcases casesR with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact ⟨cert01_0,cert01_0_ok⟩
    · exact ⟨cert02_0,cert02_0_ok⟩
    · exact ⟨cert03_0,cert03_0_ok⟩
    · exact ⟨cert04_0,cert04_0_ok⟩
    · exact ⟨cert05_0,cert05_0_ok⟩
    · exact ⟨cert06_0,cert06_0_ok⟩
    · exact ⟨cert07_0,cert07_0_ok⟩
    · exact ⟨cert08_0,cert08_0_ok⟩
    · exact ⟨cert09_0,cert09_0_ok⟩
    · exact ⟨cert10_0,cert10_0_ok⟩
    · exact ⟨cert11_0,cert11_0_ok⟩
    · exact ⟨cert12_0,cert12_0_ok⟩
    · exact ⟨cert13_0,cert13_0_ok⟩
    · exact ⟨cert14_0,cert14_0_ok⟩
    · exact ⟨cert15_0,cert15_0_ok⟩

end Capacity16.Pencil7.Branch
