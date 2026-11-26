import Mathlib.Tactic

/-! The size-twelve cross-pair covering number for parts of size sixteen and twenty. -/
open Finset
namespace CoverForty

theorem no_nine_cross_cover (X : Fin 9 → Finset (Fin 16)) (Y : Fin 9 → Finset (Fin 20))
    (cap : ∀ i, (X i).card + (Y i).card ≤ 12)
    (cover : ∀ x y, ∃ i, x ∈ X i ∧ y ∈ Y i) : False := by
  classical
  let I (y : Fin 20) := univ.filter fun i => y ∈ Y i
  let a (i : Fin 9) : ℤ := (X i).card
  let b (i : Fin 9) : ℤ := (Y i).card
  let loss (i : Fin 9) : ℤ := (b i - 6)^2
  have capacity (i) : a i + b i ≤ 12 := by dsimp [a,b]; exact_mod_cast cap i
  have bpos (i) : 0 ≤ b i := by dsimp [b]; positivity
  have localCount (y) : 16 ≤ ∑ i ∈ I y, a i := by
    have sub : (univ : Finset (Fin 16)) ⊆ (I y).biUnion X := by
      intro x _
      obtain ⟨i,hx,hy⟩ := cover x y
      exact mem_biUnion.mpr ⟨i,by simpa [I] using hy,hx⟩
    have h := (card_le_card sub).trans card_biUnion_le
    simp only [card_univ, Fintype.card_fin] at h
    dsimp only [a]
    exact_mod_cast h
  have totalArea : (320:ℤ) ≤ ∑ i, a i * b i := by
    have h := sum_le_sum (s := (univ : Finset (Fin 20))) (fun y _ => localCount y)
    simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, I, sum_filter] at h
    rw [sum_comm] at h
    simpa [sum_ite_mem, b, mul_comm] using h
  have budget : ∑ i, loss i ≤ 4 := by
    have each (i) : loss i + a i*b i ≤ 36 := by
      dsimp [loss]; nlinarith [mul_nonneg (show 0 ≤ 12-a i-b i by linarith [capacity i]) (bpos i)]
    have h := sum_le_sum (s := (univ : Finset (Fin 9))) (fun i _ => each i)
    rw [sum_add_distrib] at h
    norm_num at h
    linarith
  have rank (y) : (3:ℤ) ≤ (I y).card := by
    have subLoss : ∑ i ∈ I y, loss i ≤ ∑ i, loss i :=
      sum_le_sum_of_subset_of_nonneg (subset_univ _) (by intros; exact sq_nonneg _)
    have each (i) : 2*a i ≤ 13 + loss i := by
      dsimp [loss]; nlinarith [capacity i,sq_nonneg (b i - 5)]
    have h := sum_le_sum (s := I y) (fun i _ => each i)
    rw [← mul_sum, sum_add_distrib, sum_const, nsmul_eq_mul] at h
    linarith [localCount y]
  have totalRank : (60:ℤ) ≤ ∑ i, b i := by
    have eqv (y) : ((I y).card : ℤ) = ∑ i : Fin 9, if y ∈ Y i then (1:ℤ) else 0 := by
      simp [I, sum_boole]
    have h := sum_le_sum (s := (univ : Finset (Fin 20))) (fun y _ => rank y)
    simp_rw [eqv] at h
    rw [sum_comm] at h
    simpa [b,sum_ite_mem] using h
  have each (i) : b i ≤ 6 + loss i := by
    dsimp [loss]
    by_cases h : b i ≤ 6
    · nlinarith [sq_nonneg (b i-6)]
    · have hh : 0 ≤ (b i-6)*(b i-7) := mul_nonneg (by omega) (by omega)
      nlinarith
  have h := sum_le_sum (s := (univ : Finset (Fin 9))) (fun i _ => each i)
  rw [sum_add_distrib] at h
  norm_num at h
  linarith

/-- Split the two sides into two octets and five quartets and use their ten products. -/
theorem ten_cross_cover : ∃ (X : Fin 10 → Finset (Fin 16)) (Y : Fin 10 → Finset (Fin 20)),
    (∀ i, (X i).card + (Y i).card = 12) ∧ (∀ x y, ∃ i, x ∈ X i ∧ y ∈ Y i) := by
  let X (i : Fin 10) := univ.filter fun x : Fin 16 => x.val / 8 = i.val / 5
  let Y (i : Fin 10) := univ.filter fun y : Fin 20 => y.val / 4 = i.val % 5
  refine ⟨X,Y,?_,?_⟩
  · decide
  · intro x y
    refine ⟨⟨5*(x.val/8)+y.val/4, by omega⟩,?_,?_⟩ <;> simp [X,Y] <;> omega

#print axioms no_nine_cross_cover
#print axioms ten_cross_cover
end CoverForty
