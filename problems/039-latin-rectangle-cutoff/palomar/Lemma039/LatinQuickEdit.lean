module

public import Lemma039.LatinQuickEnergy

@[expose] public section

open Finset LatinGrid
namespace LatinQuick

variable {N k s d j : ℕ} {T D F : Finset (Fin N)}

/-- Restricting a one-direction edit to a row prefix preserves its direction. -/
theorem edit_prefix (P : Layout k N) (s : ℕ) (e : Edits T D F) (i : Fin k) (u : ℕ) :
    |discrepancy P s D i u - discrepancy P s T i u| ≤ (F.card : ℚ) := by
  let cut (A : Finset (Fin N)) := A.filter fun z => (P i z).val < u
  have sub (A : Finset (Fin N)) : cut A ⊆ A := filter_subset _ _
  have cut_union (A : Finset (Fin N)) : cut (A ∪ F) = cut A ∪ cut F := by
    ext z
    simp only [cut, mem_filter, mem_union, or_and_right]
  have ec : Edits (cut T) (cut D) (cut F) := by
    rcases e with ⟨h,r⟩ | ⟨h,r⟩
    · exact Or.inl ⟨h.mono (sub T) (sub F), (congrArg cut r).trans (cut_union T)⟩
    · exact Or.inr ⟨h.mono (sub D) (sub F), (congrArg cut r).trans (cut_union D)⟩
  calc
    _ = |((cut D).card : ℚ) - (cut T).card| := by
      unfold discrepancy
      dsimp only [cut]
      congr 1
      ring
    _ = |((cut T).card : ℚ) - (cut D).card| := abs_sub_comm _ _
    _ = ((cut F).card : ℚ) := edit_card ec rfl
    _ ≤ (F.card : ℚ) := by exact_mod_cast card_le_card (sub F)

theorem good_prefix (P : Layout k N) (g : Keys N) (e : Edits (sample s g) D F)
    (b : ¬ Bad P s d j g) (hf : (F.card : ℚ) ≤ 2*d) (i : Fin k) (u : ℕ) (hu : u ≤ N) :
    |discrepancy P s D i u| ≤ (d : ℚ)*(22+j) := by
  have a : |discrepancy P s (sample s g) i u| ≤ (d : ℚ)*(20+j) :=
    le_of_not_gt fun h => b ⟨i, ⟨u, Nat.lt_succ_of_le hu⟩, h⟩
  have c := abs_le.mp ((edit_prefix P s e i u).trans hf)
  have t := abs_le.mp a
  exact abs_le.mpr ⟨by linarith only [c.1, t.1], by linarith only [c.2, t.2]⟩

end LatinQuick
