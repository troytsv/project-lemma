module

public import Lemma039.Display
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.Ring.Pow

@[expose] public section

open Finset
namespace LatinGrid

noncomputable def tag (p : Prop) : ℚ := @ite ℚ p (Classical.propDecidable p) 1 0

theorem tag_on {p : Prop} (h : p) : tag p = 1 := by unfold tag; exact ite_eq_left h
theorem tag_off {p : Prop} (h : ¬p) : tag p = 0 := by unfold tag; exact ite_eq_right h
theorem tag_nn (p : Prop) : 0 ≤ tag p := by unfold tag; split <;> decide
theorem tag_le (p : Prop) : tag p ≤ 1 := by unfold tag; split <;> decide
theorem tag_mono {p q : Prop} (h : p → q) : tag p ≤ tag q := by
  by_cases hp : p
  · rw [tag_on (h hp)]
    exact tag_le _
  · rw [tag_off hp]
    exact tag_nn _

variable {α ι : Type} [Fintype α] [Nonempty α]

noncomputable def odds (p : α → Prop) : ℚ := avg fun x => tag (p x)

omit [Nonempty α] in
theorem odds_mono {p q : α → Prop} (h : ∀ x, p x → q x) : odds p ≤ odds q :=
  ave_mono fun x => tag_mono (h x)

omit [Nonempty α] in
theorem odds_nn (p : α → Prop) : 0 ≤ odds p := by
  unfold odds avg
  exact div_nonneg (sum_nonneg fun _ _ => tag_nn _) (by positivity)

theorem odds_le {p : α → Prop} {b : ℚ} (hb : 0 ≤ b) (h : ∀ x, p x → 1 ≤ b) :
    odds p ≤ b := by
  apply ave_le
  intro x
  by_cases hp : p x
  · exact (tag_le _).trans (h x hp)
  · exact (tag_off hp).le.trans hb

omit [Nonempty α] in
theorem odds_union (s : Finset ι) (p : ι → α → Prop) :
    odds (fun x => ∃ i ∈ s, p i x) ≤ ∑ i ∈ s, odds (p i) := by
  unfold odds
  rw [← ave_sum s (fun x i => tag (p i x))]
  apply ave_mono
  intro x
  by_cases h : ∃ i ∈ s, p i x
  · rw [tag_on h]
    obtain ⟨i,hi,hip⟩ := h
    exact (tag_on hip).ge.trans (single_le_sum (f:=fun j => tag (p j x)) (fun _ _ => tag_nn _) hi)
  · rw [tag_off h]
    exact sum_nonneg fun _ _ => tag_nn _

omit [Nonempty α] in
theorem odds_or (p q : α → Prop) :
    odds (fun x => p x ∨ q x) ≤ odds p + odds q := by
  unfold odds
  rw [← ave_add]
  apply ave_mono
  intro x
  by_cases hp : p x
  · rw [tag_on hp]
    exact (tag_le _).trans (le_add_of_nonneg_right (tag_nn _))
  · rw [tag_off hp,zero_add]
    exact tag_mono ((or_iff_right hp).mp)

theorem choose_light {p : α → Prop} (f : α → ℚ) (hf : ∀ x, 0 ≤ f x)
    {b : ℚ} (hb : 0 < b) (cost : avg f ≤ b) (good : odds p ≤ 1/4) :
    ∃ x, ¬p x ∧ f x ≤ 2*b := by
  obtain ⟨x,hx⟩ := ave_has (fun x => f x + (2*b) * tag (p x))
  rw [ave_add,ave_mul] at hx
  have hu := mul_le_mul_of_nonneg_left good (show 0 ≤ 2*b by positivity)
  unfold odds at hu
  by_cases hp : p x
  · rw [tag_on hp] at hx
    exfalso
    linarith only [hx,hf x,hu,cost,hb]
  · rw [tag_off hp] at hx
    exact ⟨x,hp,by linarith only [hx,cost,hu,hb]⟩

end LatinGrid
