module

public import Lemma031.Bill78

@[expose] public section

open Finset
namespace Stars15.Frame78
variable (z : Frame78)

/-- Count quint memberships on any subset of sites. -/
theorem site_sum78 (A : Edge) :
    (∑ x ∈ A, deg z.G x) = A.card + (A.filter (fun x => deg z.G x = 2)).card +
      2*(A.filter (fun x => deg z.G x = 3)).card := by
  have point (x : Site) (_ : x ∈ A) :
      deg z.G x = 1 + (if deg z.G x = 2 then 1 else 0) + (if deg z.G x = 3 then 2 else 0) := by
    have lo := z.minG x
    have hi := z.maxG x
    interval_cases deg z.G x <;> decide
  rw [sum_congr rfl point,sum_add_distrib,sum_add_distrib,← sum_filter,← sum_filter]
  simp [mul_comm]

/-- The 25 incidences contribute 20 ordered meetings of distinct quints
before any excess. The diagonal contributes a further 25. -/
private theorem quint_moment78 :
    (∑ x, deg z.G x * deg z.G x) = 45 + ordered z.G := by
  have u := z.moment (A := z.G) (filter_subset _ _)
  rw [sum_congr rfl z.quints,sum_const,smul_eq_mul,z.full] at u
  exact u

theorem count_sites78 :
    (univ.filter (fun x => deg z.G x = 2)).card +
      2*(univ.filter (fun x => deg z.G x = 3)).card = 10 ∧
    ordered z.G = 2*(univ.filter (fun x => deg z.G x = 3)).card := by
  have total : (∑ x, deg z.G x) = 25 := by
    rw [all_deg]
    rw [sum_congr rfl z.quints,sum_const,smul_eq_mul,z.full]
  have point (x : Site) (_ : x ∈ univ) :
      deg z.G x * deg z.G x + 2 = 3 * deg z.G x + (if deg z.G x = 3 then 2 else 0) := by
    have lo := z.minG x
    have hi := z.maxG x
    interval_cases deg z.G x <;> decide
  have m := sum_congr (s₂ := univ) rfl point
  rw [sum_add_distrib,sum_add_distrib,← mul_sum,← sum_filter,
      sum_const,sum_const,smul_eq_mul,smul_eq_mul,z.quint_moment78,total] at m
  have n := z.site_sum78 univ
  rw [total] at n
  simp only [card_univ,Fintype.card_fin] at m n
  omega

/-- Five compulsory meetings are spread over four sites. -/
theorem four_quint_hits78 (p : Edge) (hp : p ∈ z.F) :
    (∑ x ∈ p, deg z.G x) = 5 + ∑ q ∈ z.G, extra p q := by
  have u := z.contacts (A := z.G) (filter_subset _ _) (z.in_s hp)
    (disjoint_left.mp z.disj_parts hp)
  rw [u,z.full,add_comm]
  exact congrArg (5 + ·) (sum_congr rfl fun q _ => ef _ _)

theorem triple_row78 (p : Edge) (hp : p ∈ z.F) :
    (p.filter (fun x => deg z.G x = 3)).card ≤ ∑ q ∈ z.G, extra p q := by
  have degree := z.site_sum78 p
  rw [z.size_F hp,z.four_quint_hits78 p hp] at degree
  omega

def triples := univ.filter (fun x => deg z.G x = 3)
def doubles := univ.filter (fun x => deg z.G x = 2)

theorem triple_row (p : Edge) (hp : p ∈ z.F) :
    (p ∩ z.triples).card ≤ ∑ q ∈ z.G, extra q p := by
  have e : p ∩ z.triples = p.filter (fun x => deg z.G x = 3) := by ext; simp [triples]
  rw [e,sum_congr rfl (fun q _ => ef q p)]
  exact z.triple_row78 p hp

theorem triple_pay : (∑ x ∈ z.triples, deg z.F x) ≤ ∑ q ∈ z.G, z.tipCount q := by
  rw [inc]
  unfold tipCount
  rw [sum_comm (s := z.G) (t := z.F)]
  exact sum_le_sum z.triple_row

theorem sub_sum (A : Family) (v : Edge → ℝ) (T : Edge) :
    (∑ x ∈ T, load A v x) = ∑ q ∈ A, ((q ∩ T).card:ℝ)*v q := by
  simp only [load,star,sum_filter]
  rw [sum_comm]
  apply sum_congr rfl
  intro q _
  rw [← sum_filter,filter_mem_eq_inter,sum_const,nsmul_eq_mul,inter_comm]

theorem triple_money :
    (∑ x ∈ z.triples, load z.F z.w x) ≤ ∑ q ∈ z.G, z.tipCost q := by
  rw [sub_sum]
  unfold tipCost
  rw [sum_comm (s := z.G) (t := z.F)]
  apply sum_le_sum
  intro p hp
  rw [← sum_mul,← Nat.cast_sum]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast z.triple_row p hp) (z.hw p (z.in_s hp))

theorem quint_order : ordered z.G = 2*z.triples.card := z.count_sites78.2

theorem high_pair (p : Edge) (hp : p ∈ z.G) (q : Edge) (hq : q ∈ z.G)
    (e : 1 ≤ extra p q) : 5*(z.w p+z.w q) ≤ 2*(129-z.delta) := by
  have one (a : Edge) (ha : a ∈ z.G) (b : Edge) (hb : b ∈ z.G) (h : 1 ≤ extra a b) :
      z.w b ≤ 129-z.delta-4*z.w a := by
    have l := (le_mul_of_one_le_left (z.hw b (z.high_in hb))
      (show (1:ℝ) ≤ extra a b by exact_mod_cast h)).trans
      (single_le_sum (f := fun p => (extra a p:ℝ)*z.w p)
        (fun p hp => z.extra_nn a p (z.high_in hp)) hb)
    linarith only [l,(z.tip78 a ha).1,(z.tip78 a ha).2.1]
  linarith only [one p hp q hq e,one q hq p hp (by rw [ef];exact e)]

theorem many : 3 ≤ z.triples.card := by
  have up : 5*(2*z.repeatCost z.G) ≤ (ordered z.G:ℝ)*258 := by
    rw [z.repeat_both,ordered]
    simp only [Nat.cast_sum,sum_mul,mul_sum]
    apply sum_le_sum
    intro p hp
    apply sum_le_sum
    intro q hq
    by_cases h : extra p q = 0
    · simp [h]
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left (by
      linarith only [z.high_pair p hp q hq (Nat.pos_of_ne_zero h),z.dn]) (Nat.cast_nonneg _)
  by_contra! few
  have h : (ordered z.G:ℝ) ≤ 4 := by
    exact_mod_cast (show ordered z.G ≤ 4 by rw [z.quint_order];omega)
  linarith only [h,up,z.tip_total,z.tip_upper,z.dn]

end Stars15.Frame78
