module

public import Lemma036.LeapMean

@[expose] public section

open Finset
namespace LatinGrid
variable {k n : ℕ}

/-- An interval count in zero-based physical columns. -/
theorem within_columns (P : Fin n → Prop) [DecidablePred P] (a w : ℕ)
    (h : ∀ p, P p → a ≤ p.val ∧ p.val < a+w) :
    (∑ p, if P p then (1:ℚ) else 0) ≤ w := by
  rw [sum_boole]
  apply Nat.cast_le.mpr
  let S := univ.filter P
  have sub : S.image Fin.val ⊆ Ico a (a+w) := by
    intro i hi
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hi
    exact mem_Ico.mpr (h p (mem_filter.mp hp).2)
  have ht := card_le_card sub
  rw [card_image_of_injective _ Fin.val_injective,Nat.card_Ico] at ht
  exact ht.trans (by omega)

theorem edge_count (k n : ℕ) : ∑ p : Fin n, edge k p ≤ 2*k := by
  have hlo := within_columns (fun p : Fin n => p.val < k) 0 k (by intros; omega)
  have hhi := within_columns (fun p : Fin n => n ≤ p.val + k) (n-k) k (by intros; omega)
  rw [two_mul]
  refine le_trans ?_ (add_le_add hlo hhi)
  rw [← sum_add_distrib]
  apply sum_le_sum
  intro p _
  unfold edge inside
  split_ifs <;> first | norm_num; done | omega

theorem near_count (k : ℕ) (p : Fin n) :
    ∑ q : Fin n, near k p q ≤ 4*k+1 := by
  have ht := within_columns
    (fun q : Fin n => q.val ≤ p.val + 2*k ∧ p.val ≤ q.val + 2*k)
    (p.val-2*k) (4*k+1) (by intros; omega)
  push_cast at ht
  exact ht

theorem bias_row [NeZero k] :
    (∑ p : Fin n, ∑ q : Fin n, |avg (changeGap (k:=k) p q)|) ≤ 18*(k:ℚ)^2*n := by
  have hnear : (∑ p : Fin n, ∑ q : Fin n, near k p q) ≤ (n:ℚ)*(4*k+1) :=
    (sum_le_sum (s:=univ) fun p _ => near_count k p).trans_eq (by simp [nsmul_eq_mul]; ring)
  have hed := mul_le_mul_of_nonneg_left (edge_count k n) (Nat.cast_nonneg (α:=ℚ) n)
  have hkn : (n:ℚ) ≤ n*(k:ℚ) := le_mul_of_one_le_right (by positivity)
    (by exact_mod_cast NeZero.pos k)
  refine le_trans (sum_le_sum (s:=univ) fun p _ =>
    sum_le_sum (s:=univ) fun q _ => bias_budget (k:=k) p q) ?_
  simp only [← mul_sum,sum_add_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  calc
    _ ≤ (2:ℚ)*k*(9*(n:ℚ)*k) := mul_le_mul_of_nonneg_left (by linarith only [hnear,hed,hkn])
      (by positivity)
    _ = _ := by ring

theorem bias_layout [NeZero k] (P : Layout k n) :
    (∑ x, ∑ y, ∑ i, |avg (changeGap (k:=k) (P i x) (P i y))|) ≤ 18*(k:ℚ)^3*n := by
  have row (i : Fin k) :
      (∑ x, ∑ y, |avg (changeGap (k:=k) (P i x) (P i y))|) ≤ 18*(k:ℚ)^2*n := by
    have r (x : Fin n) : (∑ y, |avg (changeGap (k:=k) (P i x) (P i y))|) =
        ∑ q : Fin n, |avg (changeGap (k:=k) (P i x) q)| :=
      Equiv.sum_comp (P i) (fun q => |avg (changeGap (k:=k) (P i x) q)|)
    simp_rw [r]
    rw [Equiv.sum_comp (P i) (fun p => ∑ q, |avg (changeGap (k:=k) p q)|)]
    exact bias_row
  have sw (x : Fin n) : (∑ y, ∑ i, |avg (changeGap (k:=k) (P i x) (P i y))|) =
      ∑ i, ∑ y, |avg (changeGap (k:=k) (P i x) (P i y))| := sum_comm
  simp_rw [sw]
  rw [sum_comm]
  refine (sum_le_sum fun i _ => row i).trans_eq ?_
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  ring

end LatinGrid
