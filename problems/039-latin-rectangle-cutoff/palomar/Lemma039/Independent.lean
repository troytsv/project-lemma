module

public import Lemma039.Variance

@[expose] public section

open Finset
namespace LatinGrid
variable {m : ℕ} [NeZero m]


section Product
variable {α β : Type} [Fintype α] [Fintype β] [Nonempty α] [Nonempty β]

theorem avg_product_add (f : α → ℚ) (g : β → ℚ) :
    avg (fun p : α × β => f p.1 + g p.2) = avg f + avg g := by
  have ha := Fintype.card_pos (α := α)
  have hb := Fintype.card_pos (α := β)
  unfold avg
  rw [Fintype.sum_prod_type, Fintype.card_prod, Nat.cast_mul]
  simp only [sum_add_distrib, sum_const, card_univ, nsmul_eq_mul, ← mul_sum]
  field_simp

theorem sum_fluctuation (f : α → ℚ) : (∑ i, (f i - avg f)) = 0 := by
  have ha := Fintype.card_pos (α := α)
  unfold avg
  rw [sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul]
  field_simp
  ring

theorem variance_add (f : α → ℚ) (g : β → ℚ) :
    variance (fun p : α × β => f p.1 + g p.2) = variance f + variance g := by
  unfold variance
  rw [avg_product_add f g]
  conv_rhs => rw [← avg_product_add]
  unfold avg
  congr 1
  let u i := f i - avg f
  let v i := g i - avg g
  change (∑ p : α × β, (f p.1 + g p.2 - (avg f + avg g))^2) =
    ∑ p : α × β, (u p.1 ^2 + v p.2 ^2)
  have step (p : α × β) :
      (f p.1 + g p.2 - (avg f + avg g))^2 =
        (u p.1 ^2 + v p.2 ^2) + 2 * u p.1 * v p.2 := by
    unfold u v; ring
  simp_rw [step]
  rw [sum_add_distrib,add_eq_left]
  rw [Fintype.sum_prod_type]
  apply sum_eq_zero
  intro i _
  change (∑ y, 2 * u i * v y) = 0
  rw [← mul_sum, show ∑ y, v y = 0 from sum_fluctuation g, mul_zero]
end Product

theorem two_grids {n : ℕ} [NeZero n]
    (S : ZMod m → Finset (ZMod m)) (T : ZMod n → Finset (ZMod n))
    (c : ZMod m → ℚ) (b : ZMod n → ℚ) (hs : ∀ j, TwoBands (S j))
    (ht : ∀ l, TwoBands (T l)) (hm : sigma m ≤ 4) (hn : sigma n ≤ 4) :
    variance (fun p : (ZMod m × (ZMod m)ˣ) × (ZMod n × (ZMod n)ˣ) =>
      unitScore S c p.1 + unitScore T b p.2) ≤
        32 * ((∑ j, c j ^2) + ∑ l, b l ^2) := by
  rw [variance_add, mul_add]
  exact add_le_add (unit_variance S c hs hm) (unit_variance T b ht hn)

end LatinGrid

