module

public import Lemma040.TetraLines

@[expose] public section

namespace Capacity16.Tetra
open Finset Weighted
set_option autoImplicit false
set_option maxHeartbeats 1500000

theorem touches {S : Row} (sub : S ⊆ range 16) (hit : Hits S) :
    4 ≤ 2 * cnt S ribs + cnt S tips ∧ 3 ≤ cnt S ribs + 2 * cnt S mids ∧
    ∀ D ∈ diags, 1 ≤ cnt S D ∧ cnt S D + 2 ≤ cnt S ribs + 2 * cnt S mids ∧
      2 ≤ cnt S (cells 15) + cnt S (second D) ∧
      cnt S (cells 15) + cnt S (second D) + 2 ≤ 2 * cnt S ribs + cnt S tips := by
  have one : ∀ F ∈ seven, 1 ≤ cnt S F := fun F f => card_pos.mpr (hit F f)
  have a := one (cells 15) (by decide +kernel)
  have b := one (cells 113) (by decide +kernel)
  have c := one (cells 2338) (by decide +kernel)
  have l := one (cells 4372) (by decide +kernel)
  have x := one (cells 897) (by decide +kernel)
  have y := one (cells 1170) (by decide +kernel)
  have z := one (cells 1572) (by decide +kernel)
  have u := at_verts sub
  have v := at_diags sub
  refine ⟨by omega, by omega, ?_⟩
  intro D d
  have r := (show ∀ T ∈ diags, second T = cells 113 ∨ second T = cells 2338 ∨
      second T = cells 4372 by decide +kernel) D d
  have e := axis_cases d
  refine ⟨?_, ?_, ?_, ?_⟩
  · rcases e with rfl|rfl|rfl <;> omega
  · rcases e with rfl|rfl|rfl <;> omega
  · rcases r with r|r|r <;> rw [r] <;> omega
  · rcases r with r|r|r <;> rw [r] <;> omega

theorem price_floor {S : Row} (sub : S ⊆ range 16) (hit : Hits S)
    (large : 5 ≤ S.card) : 28 ≤ cost S := by
  obtain ⟨a,b,_⟩ := touches sub hit
  have q := priced sub
  omega

theorem exact_counts {S : Row} (sub : S ⊆ range 16) (hit : Hits S)
    (large : 5 ≤ S.card) (tight : cost S = 28) :
    S.card = 5 ∧
      ((cnt S ribs = 1 ∧ cnt S mids = 1 ∧ cnt S tips = 2 ∧ cnt S tags = 1) ∨
       (cnt S ribs = 3 ∧ cnt S mids = 0 ∧ cnt S tips = 0 ∧ cnt S tags = 2) ∨
       (cnt S ribs = 2 ∧ cnt S mids = 1 ∧ cnt S tips = 0 ∧ cnt S tags = 2)) := by
  obtain ⟨a,b,_⟩ := touches sub hit
  have q := priced sub
  have r := sizes sub
  omega

/-- Two ribs covering the four vertices form an opposite pair. For each
diagonal the number of selected ribs on it is even. -/
theorem opposite {S D : Row} (sub : S ⊆ range 16) (hit : Hits S)
    (d : D ∈ diags) (e : cnt S ribs = 2) (l : cnt S tips = 0) :
    cnt S (D ∩ ribs) ≠ 1 := by
  obtain ⟨_,_,a,b⟩ := (touches sub hit).2.2 D d
  have q := parallel sub d
  have r : cnt S (tips ∩ (cells 15 ∪ second D)) ≤ cnt S tips :=
    card_le_card (inter_subset_inter (Subset.refl S) inter_subset_left)
  omega

def Classified (D S : Row) : Prop :=
  (cnt S tags = 1 ∧ cnt S D = 1 ∧ (mid D ∈ S ∨ cnt S (stem D) = 0)) ∨
  (cnt S tags = 2 ∧ cnt S D = 1) ∨
  (cnt S tags = 2 ∧ cnt S D = 2 ∧ mid D ∈ S ∧ S ⊆ stem D ∪ tags)

theorem classify {S D : Row} (sub : S ⊆ range 16) (hit : Hits S) (d : D ∈ diags)
    (large : 5 ≤ S.card) (tight : cost S = 28) : Classified D S := by
  obtain ⟨card,forms⟩ := exact_counts sub hit large tight
  obtain ⟨a,b,_⟩ := (touches sub hit).2.2 D d
  have eq := axis_count sub d
  have core := stem_count sub d
  rcases forms with ⟨e,m,_,t⟩ | ⟨e,m,_,t⟩ | ⟨e,m,l,t⟩
  · refine Or.inl ⟨t,by omega,or_iff_not_imp_left.mpr ?_⟩
    intro no
    have : inside (mid D) S = 0 := ite_eq_right no
    omega
  · exact Or.inr (Or.inl ⟨t,by omega⟩)
  · by_cases single : cnt S D = 1
    · exact Or.inr (Or.inl ⟨t,single⟩)
    have parity := opposite sub hit d e l
    have has : mid D ∈ S := by
      by_contra no
      have : inside (mid D) S = 0 := ite_eq_right no
      omega
    have : inside (mid D) S = 1 := ite_eq_left has
    refine Or.inr (Or.inr ⟨t,by omega,has,?_⟩)
    have jn := tag_join sub d
    have size : cnt S (stem D ∪ tags) = S.card := by omega
    exact inter_eq_left.mp (eq_of_subset_of_card_le inter_subset_left size.ge)

end Capacity16.Tetra
