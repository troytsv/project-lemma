import Mathlib.Tactic

/-! The scaled nine-block obstruction for arbitrary finite subsets. The
incidence and area counts follow the first checkpoint's Bipartite.lean. -/
open Finset
namespace CoverForty

theorem scaled_nine_rigidity (n : ℕ) (hn : 0 < n)
    (X : Fin 9 → Finset (Fin (16*n))) (Y : Fin 9 → Finset (Fin (20*n)))
    (cap : ∀ i, (X i).card + (Y i).card ≤ 12*n)
    (cover : ∀ x y, ∃ i, x ∈ X i ∧ y ∈ Y i) :
    (3 ∣ n) ∧ ∀ i, 3*(X i).card = 16*n ∧ 3*(Y i).card = 20*n := by
  classical
  let t : ℤ := n
  have ht : 0 < t := by dsimp [t]; exact_mod_cast hn
  let I (y : Fin (20*n)) := univ.filter fun i => y ∈ Y i
  let a (i : Fin 9) : ℤ := (X i).card
  let b (i : Fin 9) : ℤ := (Y i).card
  let loss (i : Fin 9) : ℤ := (b i - 6*t)^2
  have capacity (i) : a i + b i ≤ 12*t := by dsimp [a,b,t]; exact_mod_cast cap i
  have bpos (i) : 0 ≤ b i := by dsimp [b]; positivity
  have localCount (y) : 16*t ≤ ∑ i ∈ I y, a i := by
    have sub : (univ : Finset (Fin (16*n))) ⊆ (I y).biUnion X := by
      intro x _
      obtain ⟨i,hx,hy⟩ := cover x y
      exact mem_biUnion.mpr ⟨i,by simpa [I] using hy,hx⟩
    have h := (card_le_card sub).trans card_biUnion_le
    simp only [card_univ, Fintype.card_fin] at h
    dsimp only [a,t]
    exact_mod_cast h
  have totalArea : 320*t^2 ≤ ∑ i, a i * b i := by
    have h := sum_le_sum (s := (univ : Finset (Fin (20*n)))) (fun y _ => localCount y)
    simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, I, sum_filter] at h
    rw [sum_comm] at h
    push_cast at h
    have he : (∑ i : Fin 9, ∑ y : Fin (20*n), if y ∈ Y i then a i else 0)
        = ∑ i : Fin 9, a i * b i := by simp [sum_ite_mem,b,mul_comm]
    rw [he] at h
    change 20*t*(16*t) ≤ _ at h
    linarith [show 20*t*(16*t) = 320*t^2 by ring]
  let slack (i : Fin 9) : ℤ := (12*t-a i-b i)*b i
  have slack_nonneg (i) : 0 ≤ slack i := mul_nonneg (by linarith [capacity i]) (bpos i)
  have budget_combined : (∑ i, loss i) + (∑ i, slack i) ≤ 4*t^2 := by
    have each (i) : loss i + slack i + a i*b i = 36*t^2 := by dsimp [loss,slack]; ring
    have h := sum_congr (s₁ := (univ : Finset (Fin 9))) rfl (fun i _ => each i)
    simp only [sum_add_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at h
    norm_num at h
    linarith
  have budget : ∑ i, loss i ≤ 4*t^2 := by
    linarith [sum_nonneg (s := (univ : Finset (Fin 9))) (fun i _ => slack_nonneg i)]
  have rank (y) : (3:ℤ) ≤ (I y).card := by
    have subLoss : ∑ i ∈ I y, loss i ≤ ∑ i, loss i :=
      sum_le_sum_of_subset_of_nonneg (subset_univ _) (by intros; exact sq_nonneg _)
    have each (i) : (2*t)*a i ≤ 13*t^2 + loss i := by
      have hc := mul_le_mul_of_nonneg_left (capacity i) (show 0 ≤ 2*t by linarith)
      dsimp [loss]
      nlinarith [sq_nonneg (b i - 5*t)]
    have h := sum_le_sum (s := I y) (fun i _ => each i)
    rw [← mul_sum, sum_add_distrib, sum_const, nsmul_eq_mul] at h
    by_contra hbad
    have hsmall : ((I y).card : ℤ) ≤ 2 := by omega
    have hcap := mul_le_mul_of_nonneg_right hsmall
      (show 0 ≤ 13*t^2 by positivity)
    have hneed := mul_le_mul_of_nonneg_left (localCount y) (show 0 ≤ 2*t by linarith)
    have hpositive : 0 < t^2 := pow_pos ht _
    nlinarith
  have totalRank : 60*t ≤ ∑ i, b i := by
    have eqv (y) : ((I y).card : ℤ) = ∑ i : Fin 9, if y ∈ Y i then (1:ℤ) else 0 := by
      simp [I, sum_boole]
    have h := sum_le_sum (s := (univ : Finset (Fin (20*n)))) (fun y _ => rank y)
    simp_rw [eqv] at h
    rw [sum_comm] at h
    simp [b,sum_ite_mem,t] at h ⊢
    linarith
  let residual (i : Fin 9) : ℤ := (3*b i - 20*t)^2
  have residual_eq (i) : residual i = 9*loss i - 12*t*b i + 76*t^2 := by
    dsimp [residual,loss]; ring
  have residual_sum : (∑ i, residual i) ≤ 0 := by
    simp_rw [residual_eq, sum_add_distrib, sum_sub_distrib, ← mul_sum]
    simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    norm_num
    have h := mul_le_mul_of_nonneg_left totalRank (show 0 ≤ 12*t by linarith)
    nlinarith
  have right_eq (i) : 3*b i = 20*t := by
    have h := single_le_sum (s := (univ : Finset (Fin 9)))
      (f := residual) (fun j _ => sq_nonneg (3*b j-20*t)) (mem_univ i)
    have hz : residual i ≤ 0 := h.trans residual_sum
    dsimp [residual] at hz
    nlinarith [sq_nonneg (3*b i-20*t)]
  have loss_eq (i) : 9*loss i = 4*t^2 := by
    dsimp [loss]
    linear_combination (3*b i - 16*t) * right_eq i
  have loss_sum : (∑ i, loss i) = 4*t^2 := by
    have h := sum_congr (s₁ := (univ : Finset (Fin 9))) rfl (fun i _ => loss_eq i)
    rw [← mul_sum] at h
    norm_num at h
    linarith
  have left_eq (i) : 3*a i = 16*t := by
    have hs := single_le_sum (s := (univ : Finset (Fin 9)))
      (f := slack) (fun j _ => slack_nonneg j) (mem_univ i)
    have hzero : slack i = 0 := by linarith [slack_nonneg i]
    have hp : b i ≠ 0 := by linarith [right_eq i]
    have hfull := (mul_eq_zero.mp hzero).resolve_right hp
    linarith [right_eq i]
  have hn' : (3 : ℕ) ∣ n := by
    have h := right_eq (0 : Fin 9)
    dsimp [b,t] at h
    omega
  refine ⟨hn', fun i => ⟨?_, ?_⟩⟩
  · have h := left_eq i
    dsimp [a,t] at h
    exact_mod_cast h
  · have h := right_eq i
    dsimp [b,t] at h
    exact_mod_cast h

#print axioms scaled_nine_rigidity
end CoverForty
