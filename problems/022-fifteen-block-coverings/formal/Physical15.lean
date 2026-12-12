import Count15
import Global15
import Star15

open Finset
namespace Stars15
namespace Model

variable (z : Model)

private def sites (j : ℕ) : Finset Site := univ.filter fun x => deg z.F x = j

private theorem ten_moments (ten : z.F.card = 10) :
    10 + ordered z.F ≤ 4 * (z.sites 4).card + 10 * (z.sites 5).card := by
  have ha : ∀ p ∈ z.F, p.card = 4 := fun _ hp => (mem_filter.mp hp).2
  have hi : ∀ p ∈ z.F, ∀ q ∈ z.F, (p ∩ q).Nonempty :=
    fun p hp q hq => z.hi p (mem_filter.mp hp).1 q (mem_filter.mp hq).1
  have b (x : Site) : deg z.F x * deg z.F x ≤ 3*deg z.F x +
      (if deg z.F x = 4 then 4 else 0) + (if deg z.F x = 5 then 10 else 0) := by
    have h := (z.ten_local ten x).1
    generalize deg z.F x = n at *
    interval_cases n <;> decide
  have tot := sum_le_sum (s := univ) (fun x _ => b x)
  rw [ordered_eq _ ha hi, sum_add_distrib,sum_add_distrib,← mul_sum,sum_deg _ ha,
    ← sum_filter,← sum_filter,sum_const,sum_const,ten] at tot
  simp only [smul_eq_mul] at tot
  unfold sites
  omega

private theorem sum_slack (A : Finset Site) :
    ∑ x ∈ A, z.slack x ≤ z.S :=
  sum_le_sum_of_subset_of_nonneg (subset_univ A) fun i _ _ => z.slack_nonneg i

private theorem sum_missing (A : Finset Site) :
    2 * ∑ x ∈ A, lost z.F x ≤ 3 * ordered z.F := by
  apply le_trans _ (sum_lost _ (fun _ hp => (mem_filter.mp hp).2))
  exact Nat.mul_le_mul_left _ (sum_le_sum_of_subset (subset_univ A))

/-- The ten-four obstruction includes the equality endpoint. Only the fours need be positive. -/
theorem no_ten (pos : ∀ p ∈ z.F, 0 < z.w p) : z.F.card ≠ 10 := by
  intro ten
  have bud := z.budget ten
  have dn : 0 ≤ z.D z.F := sum_nonneg z.deficit
  have five := z.global_bound pos z.deficit (by linarith [z.S_nonneg]) (z.pay z.F Subset.rfl)
  have moments := z.ten_moments ten
  have hi4 (x) (hx : x ∈ z.sites 4) := (z.ten_local ten x).2.2 (mem_filter.mp hx).2
  have hi5 (x) (hx : x ∈ z.sites 5) := (z.ten_local ten x).2.1 (mem_filter.mp hx).2
  have no5 : (z.sites 5).card = 0 := by
    by_contra! h
    obtain ⟨x,hx⟩ := card_pos.mp (Nat.pos_of_ne_zero h)
    obtain ⟨_,slow,stop⟩ := hi5 x hx
    have big : 3 ≤ 2 * z.S := by linarith [z.slack_le x]
    have no4 : (z.sites 4).card = 0 := by
      by_contra! bad
      obtain ⟨y,hy⟩ := card_pos.mp (Nat.pos_of_ne_zero bad)
      obtain ⟨zero,one,_⟩ := hi4 y hy
      by_cases e : lost z.F y = 0
      · linarith [zero e,z.slack_le y]
      · linarith [one (by omega)]
    have lower := sum_le_sum (s := z.sites 5) (fun y hy => (hi5 y hy).2.1)
    rw [sum_const,nsmul_eq_mul,← mul_sum] at lower
    have bound : ((z.sites 5).card : ℝ) < 2 := by linarith [z.sum_slack (z.sites 5)]
    have c : (z.sites 5).card < 2 := by exact_mod_cast bound
    have miss := z.sum_missing (z.sites 5)
    have nonzero : 1 ≤ ∑ y ∈ z.sites 5, lost z.F y :=
      (hi5 x hx).1.trans (single_le_sum (fun _ _ => Nat.zero_le _) hx)
    omega
  have supply := z.sum_missing (z.sites 4)
  by_cases large : 3 ≤ z.S
  · have h (x) (hx : x ∈ z.sites 4) : 3 ≤ z.slack x := by
      obtain ⟨a,b,_⟩ := hi4 x hx
      by_cases e : lost z.F x = 0
      · exact a e
      · linarith [b (by omega)]
    have tot := sum_le_sum h
    rw [sum_const,nsmul_eq_mul] at tot
    have small : ((z.sites 4).card : ℝ) < 2 := by linarith [z.sum_slack (z.sites 4)]
    have sc : (z.sites 4).card < 2 := by exact_mod_cast small
    omega
  have one (x) (hx : x ∈ z.sites 4) : 1 ≤ lost z.F x := by
    by_contra! h
    linarith [(hi4 x hx).1 (by omega),z.slack_le x]
  by_cases smallJ : ordered z.F ≤ 2
  · have tot := sum_le_sum one
    rw [sum_const,smul_eq_mul,mul_one] at tot
    have stronger : 2 * ∑ x ∈ z.sites 4, lost z.F x ≤ 2 * ordered z.F :=
      le_trans (Nat.mul_le_mul_left _ (sum_le_sum_of_subset (subset_univ _))) (small_lost z.F smallJ)
    omega
  have two (x) (hx : x ∈ z.sites 4) : 2 ≤ lost z.F x := by
    have j : (3 : ℝ) ≤ ordered z.F := by exact_mod_cast (show 3 ≤ ordered z.F by omega)
    by_contra! h
    have eq : lost z.F x = 1 := by have := one x hx; omega
    linarith [(hi4 x hx).2.2 eq, five.2, z.S_nonneg]
  have tot := sum_le_sum two
  rw [sum_const,smul_eq_mul] at tot
  obtain ⟨lim,_⟩ := five
  omega
end Model

theorem six_real (s : Finset (Finset (Fin 15))) (w : Finset (Fin 15) → ℝ)
    (hi : ∀ p ∈ s, ∀ q ∈ s, (p ∩ q).Nonempty)
    (hw : ∀ p ∈ s, 0 ≤ w p)
    (hm : 81 ≤ ∑ p ∈ s, w p)
    (hc : ∀ x, (∑ p ∈ s with x ∈ p, w p) ≤ 24)
    (x : Fin 15)
    (six : (s.filter (fun p => p.card = 4 ∧ x ∈ p)).card = 6) :
    20 ≤ 3 * ∑ p ∈ s with p.card = 4 ∧ x ∈ p, (5 - w p) := by
  let z : Model := ⟨s,w,hi,hw,hm,hc⟩
  have he : star z.F x = s.filter (fun p => p.card = 4 ∧ x ∈ p) := by
    ext p
    simp [star,Model.F,z,and_assoc]
  have h : deg z.F x = 6 := by rw [deg,he,six]
  have bound := z.at_six x h
  rw [Model.D,he] at bound
  exact bound

theorem ten_real (s : Finset (Finset (Fin 15))) (w : Finset (Fin 15) → ℝ)
    (hi : ∀ p ∈ s, ∀ q ∈ s, (p ∩ q).Nonempty)
    (hw : ∀ p ∈ s, 0 ≤ w p)
    (hm : 81 ≤ ∑ p ∈ s, w p)
    (hc : ∀ x, (∑ p ∈ s with x ∈ p, w p) ≤ 24)
    (pos : ∀ p ∈ s, p.card = 4 → 0 < w p) :
    (s.filter (fun p => p.card = 4)).card ≠ 10 := by
  let z : Model := ⟨s,w,hi,hw,hm,hc⟩
  exact z.no_ten (fun p hp => pos p (mem_filter.mp hp).1 (mem_filter.mp hp).2)

end Stars15
