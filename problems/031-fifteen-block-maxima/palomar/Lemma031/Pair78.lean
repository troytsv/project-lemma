module

public import Lemma031.BigMixed78

@[expose] public section

open Finset
namespace Stars15.Frame78
variable (z : Frame78)

theorem incidence78 (A : Family) (f : Site → ℕ) :
    (∑ x, deg A x * f x) = ∑ p ∈ A, ∑ x ∈ p, f x := by
  calc
    _ = ∑ x : Site, ∑ p ∈ A, if x ∈ p then f x else 0 := by
      apply sum_congr rfl
      intro x _
      rw [← sum_filter,sum_const,smul_eq_mul]
      rfl
    _ = _ := by
      rw [sum_comm]
      simp only [← sum_filter, filter_mem_eq_inter, univ_inter]

theorem internal {A : Family} (a : A ⊆ z.s) (p : Edge) (hp : p ∈ A) :
    (∑ x ∈ p, deg A x) = p.card + (A.card - 1) + ∑ q ∈ A, extra p q := by
  have h (q : Edge) (hq : q ∈ A.erase p) : (q ∩ p).card = 1 + extra p q := by
    have ne := (mem_erase.mp hq).1
    have := card_pos.mpr (z.hi q (a (mem_erase.mp hq).2) p (a hp))
    rw [ef,extra,ite_eq_right ne]
    omega
  rw [inc, ← add_sum_erase A (fun q => (q ∩ p).card) hp,inter_self,sum_congr rfl h,
    sum_add_distrib,sum_const,smul_eq_mul,mul_one,card_erase_of_mem hp,
    ← add_sum_erase A (fun q => extra p q) hp,show extra p p = 0 by simp [extra]]
  omega

theorem moment {A : Family} (a : A ⊆ z.s) :
    (∑ x, deg A x * deg A x) =
    (∑ p ∈ A, p.card) + A.card*(A.card-1) + ordered A := by
  rw [incidence78, sum_congr rfl (z.internal a),sum_add_distrib,sum_add_distrib,
    sum_const,smul_eq_mul,ordered]

theorem off_moment {A : Family} (a : A ⊆ z.s) (x : Site) (size : A.card = 8)
    (tot : (∑ p ∈ A, p.card) = 36) (off : ∀ p ∈ A, x ∉ p) : 4 ≤ ordered A := by
  have sum := all_deg A
  have squares := z.moment a
  rw [tot,size] at squares
  rw [tot] at sum
  have zero : deg A x = 0 := by
    rw [deg,star,card_eq_zero,filter_eq_empty_iff]
    exact off
  have point (y : Site) : 5*deg A y ≤ deg A y * deg A y + 6 := by
    by_cases lo : deg A y ≤ 2
    · interval_cases deg A y <;> decide
    · have a : 3 ≤ deg A y := by omega
      nlinarith [Nat.mul_le_mul_left (deg A y - 3) (show 2 ≤ deg A y by omega)]
  have bound := sum_le_sum (s := univ.erase x) (fun y _ => point y)
  rw [← add_sum_erase _ _ (mem_univ x),zero] at sum squares
  rw [← mul_sum,sum_add_distrib,sum_const,smul_eq_mul,
    card_erase_of_mem (mem_univ x),card_univ,Fintype.card_fin] at bound
  omega

def between (A B : Family) : ℕ := ∑ p ∈ A, ∑ q ∈ B, extra p q

theorem ordered_split {A B : Family} (d : Disjoint A B) :
    ordered (A ∪ B) = ordered A + 2*between A B + ordered B := by
  have e : (∑ p ∈ B, ∑ q ∈ A, extra p q) = ∑ q ∈ A, ∑ p ∈ B, extra q p := by
    rw [sum_comm]
    exact sum_congr rfl fun q _ => sum_congr rfl fun p _ => ef _ _
  unfold ordered between
  simp only [sum_union d,sum_add_distrib,e]
  omega

theorem repeat_both (A : Family) : 2*z.repeatCost A =
    ∑ p ∈ A, ∑ q ∈ A, (extra p q:ℝ)*(z.w p + z.w q) := by
  have e : (∑ p ∈ A, ∑ q ∈ A, (extra p q:ℝ)*z.w p) = z.repeatCost A := by
    rw [sum_comm]
    exact sum_congr rfl fun q _ => sum_congr rfl fun p _ => by rw [ef]
  simp only [mul_add,sum_add_distrib,e,two_mul]
  rfl

theorem four_pairs {A : Family} (a : A ⊆ z.F) :
    (34 - z.D A)*(ordered A:ℝ) ≤ 2*z.repeatCost A := by
  rw [z.repeat_both, mul_comm, ordered]
  simp only [Nat.cast_sum,sum_mul]
  apply sum_le_sum
  intro p hp
  apply sum_le_sum
  intro q hq
  by_cases eq : p = q
  · simp [eq,extra]
  have h := z.d_mono (show ({p,q} : Family) ⊆ A by simp [insert_subset_iff,hp,hq]) a
  rw [D,sum_pair eq] at h
  exact mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _)

theorem between_floor (A : Family) {B : Family} (b : B ⊆ z.G)
    (L : ℝ) (lb : ∀ q ∈ B, L ≤ z.w q) : L*(between A B:ℝ) ≤ z.highCost A := by
  rw [mul_comm,between]
  simp only [Nat.cast_sum,sum_mul]
  apply sum_le_sum
  intro p _
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (f := fun q => (extra p q:ℝ)*z.w q)
    b (fun q h _ => z.extra_nn p q (z.high_in h)))
  exact sum_le_sum fun q h => mul_le_mul_of_nonneg_left (lb q h) (Nat.cast_nonneg _)

end Stars15.Frame78
