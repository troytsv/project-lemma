module

public import Lemma036.GapBudget

@[expose] public section

open Finset
namespace LatinGrid
variable {k n : ℕ} [NeZero k]

theorem mean_abs_of_sq {α : Type} [Fintype α] [Nonempty α]
    (f : α → ℚ) (b : ℚ) (hb : 0 < b) (h : avg (fun x => f x ^2) ≤ b^2) :
    avg (fun x => |f x|) ≤ b := by
  apply (mul_le_mul_iff_right₀ hb).mp
  linarith only [h,abs_from_sq f b]

theorem shake_pair (P : Layout k n) (x y : Fin n) (hn : (k:ℕ)^3 ≤ n^2) :
    avg (fun ω => |rowDist (shaken P ω) x y - rowDist P x y|) ≤
      2*n + ∑ i, |avg (changeGap (k:=k) (P i x) (P i y))| := by
  let f (i : Fin k) := changeGap (k:=k) (P i x) (P i y)
  let total (ω : Fin k → Leap k) := ∑ i, f i (ω i)
  let μ := ∑ i, avg (f i)
  have e (ω : Fin k → Leap k) :
      rowDist (shaken P ω) x y - rowDist P x y = total ω := by
    rw [rowDist,rowDist,← sum_sub_distrib]
    rfl
  have sq : avg (fun ω => (total ω - μ)^2) ≤ (2*(n:ℚ))^2 := by
    simp only [total,μ,← sum_sub_distrib,indep_var]
    calc
      _ ≤ ∑ _i : Fin k, (2*(k:ℚ))^2 := by
        apply sum_le_sum
        intro i _
        exact var_le_sq _ (gap_change_bound (P i x) (P i y))
      _ ≤ _ := by
        rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
        have h : (k:ℚ)^3 ≤ (n:ℚ)^2 := by exact_mod_cast hn
        linarith only [h]
  simp_rw [e]
  have ht := avg_triangle total μ 0
  simp only [sub_zero] at ht
  apply ht.trans
  exact add_le_add (mean_abs_of_sq _ _ (by have := Fin.pos x; positivity) sq)
    (abs_sum_le_sum_abs _ _)

theorem shake_raw (P : Layout k n) (hn : (k:ℕ)^3 ≤ n^2) :
    avg (fun ω => raw (shaken P ω)) ≤ raw P + 10*(n:ℚ)^3 := by
  have hg := ave_mono (fun ω => raw_growth P (shaken P ω))
  simp only [ave_mul,ave_add,ave_const,ave_sum] at hg
  have hp := (sum_le_sum (s:=univ) fun x =>
    fun _ => sum_le_sum (s:=univ) fun y _ => shake_pair P x y hn)
  simp only [sum_add_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at hp
  have h : (k:ℚ)^3 ≤ (n:ℚ)^2 := by exact_mod_cast hn
  have hm := mul_le_mul_of_nonneg_right h (Nat.cast_nonneg (α:=ℚ) n)
  linarith only [hg,hp,bias_layout P,hm]

end LatinGrid
