module

public import Lemma039.LatinBTSlope

@[expose] public section

open Finset LatinPhase
noncomputable section
namespace LatinBetween

private theorem sq_as_sum {A : Type*} (s : Finset A) (f : A → ℝ) :
    (∑ a ∈ s, f a)^2 = ∑ x ∈ s ×ˢ s, f x.1 * f x.2 := by
  rw [sq, sum_product, sum_mul]
  exact sum_congr rfl fun _ _ => mul_sum _ _ _

theorem gram_switch {A D : Type*} (s : Finset A) (t : Finset D) (F : A → D → ℝ) :
    (∑ x ∈ t, ∑ y ∈ t, (∑ r ∈ s, F r x * F r y)^2) =
    ∑ r ∈ s, ∑ v ∈ s, (∑ x ∈ t, F r x * F v x)^2 := by
  let J (u : D × D) (v : A × A) := F v.1 u.1 * F v.1 u.2 * (F v.2 u.1 * F v.2 u.2)
  calc
    _ = ∑ u ∈ t ×ˢ t, ∑ v ∈ s ×ˢ s, J u v := by
      rw [sum_product]
      exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => sq_as_sum _ _
    _ = _ := by
      rw [sum_comm, sum_product]
      refine sum_congr rfl fun r _ => sum_congr rfl fun v _ => ?_
      rw [sq_as_sum]
      exact sum_congr rfl fun _ _ => by unfold J; ring

abbrev G (m p : ℕ) := H m × ZMod p

variable {m p : ℕ} [NeZero m] [Fact p.Prime]

def signal (r X : G m p) : ℝ := saw (theta r.1 X.1 + arg (r.2 * X.2))

def prodMean (X Y : G m p) : ℝ :=
  (∑ r ∈ gridRows m p, signal r X * signal r Y) / ((B m:ℝ) * width p)

theorem card_G (m p : ℕ) [NeZero m] [NeZero p] :
    Fintype.card (G m p) = m^2*p := by
  rw [Fintype.card_prod, card_H, ZMod.card]

theorem card_gridRows (m p : ℕ) [NeZero m] [NeZero p] :
    ((gridRows m p).card : ℝ) = (B m:ℝ) * width p := by
  rw [gridRows, card_product, card_L, card_star, Nat.cast_mul, width_nat]

theorem corr_as_mean (r s : G m p) :
    corr r.1 s.1 r.2 s.2 =
      (∑ X : G m p, signal r X * signal s X) / ((m:ℝ)^2*p) := by
  rw [Fintype.sum_prod_type, sum_comm, corr, div_div, mul_comm (p:ℝ)]
  rfl

theorem gram_identity (m p : ℕ) [NeZero m] [Fact p.Prime] :
    (∑ X : G m p, ∑ Y : G m p, (prodMean X Y)^2) / ((m:ℝ)^2*p)^2 =
    (∑ r ∈ gridRows m p, ∑ s ∈ gridRows m p, (corr r.1 s.1 r.2 s.2)^2) /
      ((B m:ℝ) * width p)^2 := by
  simp only [prodMean, corr_as_mean, div_pow, ← sum_div]
  rw [gram_switch (gridRows m p) univ signal, div_div, div_div, mul_comm (((B m:ℝ)*width p)^2)]

/-- The full mean square uses independent inputs and every nonzero multiplier. -/
theorem gram_bound (m p : ℕ) [NeZero m] [Fact p.Prime] (hp : m < p) :
    (∑ X : G m p, ∑ Y : G m p, (prodMean X Y)^2) / ((m:ℝ)^2*p)^2 ≤
      (2 * 227^2 * (m:ℝ)) / ((B m:ℝ) * width p) := by
  rw [gram_identity]
  have hb : 0 < (B m:ℝ) := by exact_mod_cast B_pos (NeZero.pos m)
  have hw := width_pos (Fact.out : p.Prime).one_lt
  have h (r : G m p) (hr : r ∈ gridRows m p) :
      (∑ s ∈ gridRows m p, (corr r.1 s.1 r.2 s.2)^2) ≤ 227^2 * (2*(m:ℝ)) := by
    obtain ⟨ha,hj⟩ := mem_product.mp hr
    exact row_sum hp ha (mem_star.mp hj)
  refine (div_le_div_of_nonneg_right (sum_le_sum h) (by positivity)).trans_eq ?_
  rw [sum_const, nsmul_eq_mul, card_gridRows]
  field_simp

end LatinBetween
end
