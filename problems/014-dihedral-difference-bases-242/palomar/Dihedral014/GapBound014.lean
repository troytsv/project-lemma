module

public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Nat.Sqrt
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic

@[expose] public section

namespace GapBound014

open Finset

/-- Covering the integers above u and below m by a list of nonnegative
    weights consumes at least their sum, even if other weights repeat. -/
theorem triangular_cover (b m u : ℕ) (v : Fin b → ℕ)
    (cover : ∀ k, u < k → k < m → ∃ i, v i = k) :
    m ^ 2 ≤ u * (u + 1) + m + 2 * ∑ i, v i := by
  let s := range (u + 1)
  let t := univ.image v
  have sub : range m ⊆ s ∪ t := by
    intro k hk
    by_cases h : k ≤ u
    · exact mem_union_left _ (mem_range.mpr (by omega))
    · obtain ⟨i, hi⟩ := cover k (by omega) (mem_range.mp hk)
      exact mem_union_right _ (mem_image.mpr ⟨i, mem_univ _, hi⟩)
  have hsub : (∑ k ∈ range m, k) ≤ ∑ k ∈ s ∪ t, k :=
    sum_le_sum_of_subset sub
  have him : (∑ k ∈ t, k) ≤ ∑ i, v i :=
    sum_image_le_of_nonneg (f := id) (fun _ _ => Nat.zero_le _)
  have hu := sum_union_inter (s₁ := s) (s₂ := t) (f := id)
  change (∑ k ∈ s ∪ t, k) + (∑ k ∈ s ∩ t, k) =
    (∑ k ∈ s, k) + (∑ k ∈ t, k) at hu
  have hs : (∑ k ∈ range m, k) ≤ (∑ k ∈ range (u+1), k) + ∑ i, v i := by
    change (∑ k ∈ range m, k) ≤ (∑ k ∈ s, k) + ∑ i, v i
    omega
  have low := sum_range_id_mul_two (u + 1)
  simp only [Nat.add_sub_cancel] at low
  rcases m with _ | j
  · simp
  · have high := sum_range_id_mul_two (j+1)
    simp only [Nat.add_sub_cancel] at high
    nlinarith

/-- The physical bridge supplies v as the successive sums of gap deficits. -/
theorem span_polynomial (a b m h t : ℕ) (v : Fin b → ℕ) (hm : m = a + h)
    (cover : ∀ k, 3*h < k → k < m → ∃ i, v i = k)
    (total : ∑ i, v i = 2*(b*h+t)) :
    m^2 ≤ 4*(b*h+t) + m + 3*h*(3*h+1) := by
  subst m
  have g := triangular_cover b (a+h) (3*h) v cover
  rw [total] at g
  omega

/-- Linear consequence with a uniform additive error in the size imbalance. -/
theorem linear_of_polynomial (a b m h t : ℕ) (hm : m = a+h) (ht : t ≤ a)
    (poly : m^2 ≤ 4*(b*h+t) + m + 3*h*(3*h+1)) :
    a ≤ 4*h + (b-a) + 6 := by
  subst m
  by_contra! hf
  let d := b-a
  have hd : 4*h+d+6 < a := hf
  have hb : b ≤ a+d := by dsimp [d]; omega
  have hsmall : 4*h ≤ a := by omega
  have hsq := Nat.mul_le_mul_right (2*h) hsmall
  have hpoly : a^2 ≤ 4*b*h + 6*a := by nlinarith
  have hmul := Nat.mul_lt_mul_of_pos_right hd (show 0 < a+d by omega)
  have hbound := Nat.mul_le_mul_right (4*h) hb
  nlinarith

theorem linear_span (a b m h t : ℕ) (v : Fin b → ℕ) (hm : m = a+h) (ht : t ≤ a)
    (cover : ∀ k, 3*h < k → k < m → ∃ i, v i = k)
    (total : ∑ i, v i = 2*(b*h+t)) :
    a ≤ 4*h + (b-a) + 6 :=
  linear_of_polynomial a b m h t hm ht (span_polynomial a b m h t v hm cover total)

theorem sharp_span (p r a b h : ℕ) (parts : (a+r=p ∧ b=p+1+r) ∨ (b+r=p ∧ a=p+1+r))
    (linear : a ≤ 4*h + (b-a) + 6) : p ≤ 4*h + 3*r + 7 := by
  rcases parts with ⟨_,_⟩ | ⟨_,_⟩ <;> omega

theorem uniform_sqrt_span (p r a b h : ℕ)
    (parts : (a+r=p ∧ b=p+1+r) ∨ (b+r=p ∧ a=p+1+r))
    (feasible : r*(r+1) ≤ p) (linear : a ≤ 4*h+(b-a)+6) :
    p ≤ 4*h+3*p.sqrt+7 := by
  have hs : r ≤ p.sqrt := Nat.le_sqrt.mpr (by nlinarith)
  have bound := sharp_span p r a b h parts linear
  omega

/-- The stricter local packing cutoff gives a sharper finite obstruction. -/
theorem refined_polynomial (a b m t : ℕ) (v : Fin b → ℕ)
    (cover : ∀ k, 3*m+t-4*a < k → k < m → ∃ i, v i = k)
    (total : ∑ i, v i = 2*(b*(m-a)+t)) :
    m^2 ≤ (3*m+t-4*a)*(3*m+t-4*a+1) + m + 4*(b*(m-a)+t) := by
  have g := triangular_cover b m (3*m+t-4*a) v cover
  rw [total] at g
  omega

def required_span_11 : Nat → Nat
  | 9 => 11
  | 10 => 12
  | 11 => 13
  | 12 => 15
  | 13 => 18
  | 14 => 25
  | _ => 0

private theorem small_parameters : ∀ (a : Fin 15) (m : Fin 25),
    let b := 23-a.val
    let t := a.val*b-121
    let u := 3*m.val+t-4*a.val
    9 ≤ a.val → a.val ≤ m.val →
    121 ≤ 2*m.val-1+b*(b-1) →
    m.val^2 ≤ u*(u+1) + m.val + 4*(b*(m.val-a.val)+t) →
    required_span_11 a.val ≤ m.val := by decide +kernel

/-- The six order-242 bounds from oriented difference capacity and the
    two-gap constraint, applicable whenever the cyclic hull has length m. -/
theorem finite_span_11 (a b m : ℕ) (pa : 9 ≤ a) (qa : a ≤ 14)
    (parts : a+b=23) (hm : a ≤ m) (capacity : 121 ≤ 2*m-1+b*(b-1))
    (poly : 3*m ≤ 121 →
      let t := a*b-121
      let u := 3*m+t-4*a
      m^2 ≤ u*(u+1) + m + 4*(b*(m-a)+t)) :
    required_span_11 a ≤ m := by
  by_cases h : m < 25
  · obtain rfl : b = 23-a := by omega
    exact small_parameters ⟨a,by omega⟩ ⟨m,h⟩ pa hm capacity (poly (by omega))
  · have bound : required_span_11 a ≤ 25 := by
      have chk : ∀ i : Fin 15, required_span_11 i.val ≤ 25 := by decide +kernel
      exact chk ⟨a,by omega⟩
    omega

end GapBound014
