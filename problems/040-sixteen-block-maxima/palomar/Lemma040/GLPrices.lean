module

public import Lemma040.GLBase

@[expose] public section

namespace Capacity16.Grid
open Finset
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 2400

variable {k v : Nat} {A : Finset (Finset Nat)} {w : Finset Nat → Nat}

/-- Add three to each end in the first tariff. The center itself now gives strictness. -/
def first (i : Nat) : Nat :=
  3 + 9*(if i ∈ hubs then 1 else 0) + 6*(if i ∈ ends then 1 else 0) +
    5*(if i ∈ cells then 1 else 0)

def second (i : Nat) : Nat :=
  6 + 3*(if i ∈ center then 1 else 0) + (if i ∈ cells then 1 else 0)

theorem sum_first : (∑ i ∈ range 16, first i) = 123 := by decide +kernel
theorem sum_second : (∑ i ∈ range 16, second i) = 117 := by decide +kernel

theorem units (S : Mask) (p : Nat) : (∑ _ ∈ S, p) = p*S.card := by
  rw [card_eq_sum_ones,mul_sum]
  simp only [Nat.mul_one]

theorem on_first (S : Mask) :
    (∑ i ∈ S, first i) = 3*S.card + 9*(S ∩ hubs).card + 6*(S ∩ ends).card + 5*(cell S).card := by
  simp only [first,cell,sum_add_distrib,← mul_sum,← sum_filter,← card_eq_sum_ones,
    filter_mem_eq_inter]
  rw [units S 3]

theorem on_second (S : Mask) :
    (∑ i ∈ S, second i) = 6*S.card + 3*(core S).card + (cell S).card := by
  simp only [second,cell,core,sum_add_distrib,← mul_sum,← sum_filter,← card_eq_sum_ones,
    filter_mem_eq_inter]
  rw [units S 6]

theorem pos_core (h : Weighted k v A w) (g : Weighted.fours A = grid7)
    {S : Mask} (s : S ∈ A) : 0 < (core S).card :=
  card_pos.mpr (h.meet S s center (grid_in g cen))

theorem first_lower (h : Weighted k v A w) (k3 : 3 ≤ k) (large : 41*k ≤ 12*v)
    (g : Weighted.fours A = grid7) (abs : link ∉ A)
    {S : Mask} (s : S ∈ A) : 36 ≤ ∑ i ∈ S, first i := by
  by_cases eq : S.card = 4
  · have f : S ∈ grid7 := g ▸ (show S ∈ Weighted.fours A from mem_filter.mpr ⟨s,eq⟩)
    exact (show ∀ X ∈ grid7, 36 ≤ ∑ i ∈ X, first i by decide +kernel) S f
  rw [on_first]
  have partS := parts (h.sub S s)
  have c := core_card S
  have mid := pos_core h g s
  have top : (tag S).card ≤ 3 := by
    have sub : tag S ⊆ tags := inter_subset_right
    exact (card_le_card sub).trans (by decide)
  have sz := h.min_four k3 large s
  have missing : 2 ≤ (S ∩ hubs).card ∨ 3 ≤ (cell S).card :=
    (le_or_gt _ _).imp_right (few_hubs h g s)
  by_contra bad
  have el := link_of_counts h g s (by omega) (by omega) (by omega)
  exact abs (el ▸ s)

theorem connector (h : Weighted k v A w) (k3 : 3 ≤ k) (large : 41*k ≤ 12*v)
    (g : Weighted.fours A = grid7) : link ∈ A := by
  by_contra abs
  have cenA := grid_in g cen
  have bound : 36*v < 123*k := by
    calc
      _ = ∑ S ∈ A, 36*w S := by rw [← mul_sum,h.total]
      _ < ∑ S ∈ A, (∑ i ∈ S, first i) * w S := by
        apply sum_lt_sum (fun S s => Nat.mul_le_mul_right _ (first_lower h k3 large g abs s))
        exact ⟨center,cenA,Nat.mul_lt_mul_of_pos_right (by decide +kernel) (h.pos _ cenA)⟩
      _ ≤ _ := by simpa only [sum_first] using h.price_le first
  omega

theorem second_gap (h : Weighted k v A w) (g : Weighted.fours A = grid7)
    {S : Mask} (s : S ∈ A) (sz : 5 ≤ S.card) :
    36 ≤ (∑ i ∈ S, second i) ∧ ((∑ i ∈ S, second i) = 36 → S = link ∨ Trip S) := by
  rw [on_second]
  have partS := parts (h.sub S s)
  have cenS := core_card S
  have mid := pos_core h g s
  have missing : 2 ≤ (S ∩ hubs).card ∨ 3 ≤ (cell S).card :=
    (le_or_gt _ _).imp_right (few_hubs h g s)
  have top : (tag S).card ≤ 3 := by
    have sub : tag S ⊆ tags := inter_subset_right
    exact (card_le_card sub).trans (by decide)
  refine ⟨by omega, fun eq => ?_⟩
  by_cases c : (core S).card = 1
  · exact Or.inr ⟨c,by omega,by omega⟩
  exact Or.inl (link_of_counts h g s (by omega) (by omega) (by omega))

def adjusted (S : Mask) : Nat :=
  (∑ i ∈ S, second i) + if S ∈ spokes then 6 else 0

theorem charges (h : Weighted k v A w) (k3 : 3 ≤ k) (large : 41*k ≤ 12*v)
    (g : Weighted.fours A = grid7)
    {S : Mask} (s : S ∈ A) : 36 ≤ adjusted S ∧
      (adjusted S = 36 → S ∈ grid7 ∨ S = link ∨ Trip S) := by
  by_cases c : S.card = 4
  · have f : S ∈ grid7 := g ▸ (show S ∈ Weighted.fours A from mem_filter.mpr ⟨s,c⟩)
    have t := (show ∀ X ∈ grid7, 36 ≤ adjusted X by decide +kernel) S f
    exact ⟨t,fun _ => Or.inl f⟩
  have n : S ∉ spokes := fun x => c (sp_four x)
  rw [adjusted, ite_eq_right n, Nat.add_zero]
  have gap := second_gap h g s (by have := h.min_four k3 large s; omega)
  exact ⟨gap.1,fun eq => Or.inr (gap.2 eq)⟩

end Capacity16.Grid
