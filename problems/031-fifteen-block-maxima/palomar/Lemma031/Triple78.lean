module

public import Lemma031.Sites78

@[expose] public section

open Finset
namespace Stars15.Frame78
variable (z : Frame78)

theorem quint_visits (p : Edge) (hp : p ∈ z.G) :
    (p ∩ z.doubles).card + 2*(p ∩ z.triples).card =
      4 + ∑ q ∈ z.G, extra q p := by
  have u := z.internal (A := z.G) (filter_subset _ _) p hp
  rw [z.site_sum78 p,z.full,sum_congr rfl (fun q _ => ef p q)] at u
  have a : p ∩ z.triples = p.filter (fun x => deg z.G x = 3) := by ext; simp [triples]
  have b : p ∩ z.doubles = p.filter (fun x => deg z.G x = 2) := by ext; simp [doubles]
  rw [a,b]
  omega

theorem weighted_visits :
    (∑ x ∈ z.doubles, load z.G z.w x) + 2*(∑ x ∈ z.triples, load z.G z.w x) =
    4*z.H + z.repeatCost z.G := by
  rw [sub_sum,sub_sum,mul_sum,H,mul_sum,repeatCost,sum_comm (s := z.G) (t := z.G),
    ← sum_add_distrib,← sum_add_distrib]
  apply sum_congr rfl
  intro p hp
  have u : ((p ∩ z.doubles).card:ℝ) + 2*((p ∩ z.triples).card:ℝ) =
      4 + ∑ q ∈ z.G, (extra q p:ℝ) := by exact_mod_cast z.quint_visits p hp
  rw [← sum_mul,← mul_assoc,← add_mul,← add_mul,u]

theorem double_weight (x : Site) (h : x ∈ z.doubles) :
    z.H-3*(129-z.delta)/4 ≤ load z.G z.w x := by
  have m : (star z.G x).card = 2 := (mem_filter.mp h).2
  have sub : star z.G x ⊆ z.G := filter_subset _ _
  have up := z.q_bound (z.G \ star z.G x) (sdiff_subset.trans z.GQ)
  rw [card_sdiff_of_subset sub,z.full,m] at up
  norm_num at up
  have e : (∑ q ∈ z.G \ star z.G x, z.w q) + load z.G z.w x = z.H := sum_sdiff sub
  linarith

/-- The aggregate triple-site deficit is at most the total four-cost.
Using the double sites as well eliminates the borderline case r = 4. -/
theorem three : z.triples.card = 3 := by
  have split : (∑ x ∈ z.triples, load z.F z.w x) + (∑ x ∈ z.triples, load z.G z.w x) =
      (z.triples.card:ℝ)*78 := by
    rw [← sum_add_distrib]
    simp only [z.parts,z.equality,sum_const,nsmul_eq_mul]
  have d := sum_le_sum z.double_weight
  rw [sum_const,nsmul_eq_mul] at d
  have totals : z.doubles.card + 2*z.triples.card = 10 := z.count_sites78.1
  have u := z.weighted_visits
  have l := z.many
  by_contra bad
  rcases (show z.triples.card = 4 ∨ z.triples.card = 5 by omega) with f|f
  · norm_num [show z.doubles.card = 2 by omega] at d
    norm_num [f] at split
    linarith only [split,d,u,z.tip_total,z.tip_upper,z.all_mass,z.triple_money,z.du]
  · norm_num [show z.doubles.card = 0 by omega] at d
    norm_num [f] at split
    linarith only [split,d,u,z.tip_total,z.tip_upper,z.all_mass,z.triple_money,z.dn]

end Stars15.Frame78
