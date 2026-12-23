module

public import Lemma031.Triple78

@[expose] public section

open Finset
namespace Stars15.Frame78
variable (z : Frame78)

noncomputable def payment : ℝ := ∑ q ∈ z.G, z.tipCost q
def uses : ℕ := ∑ q ∈ z.G, z.tipCount q

theorem full_value (x : Site) : load z.F z.w x + load z.G z.w x = 78 :=
  (z.parts x).trans (z.equality x)

theorem fee_range {x : Site} (h : x ∈ z.triples) :
    load z.G z.w x ≤ 78 ∧ 78 ≤ load z.G z.w x + z.payment := by
  have bound : load z.F z.w x ≤ z.payment :=
    le_trans (single_le_sum (f := load z.F z.w)
      (fun _ _ => sum_nonneg (fun p hp => z.hw p (z.in_s (mem_filter.mp hp).1))) h)
      z.triple_money
  exact ⟨z.subload (A := z.G) (filter_subset _ _) x,by linarith [z.full_value x]⟩

theorem single_fee {x : Site} (h : x ∈ z.triples) (low : z.uses ≤ 1) :
    load z.G z.w x = 78 ∨ load z.G z.w x + z.payment = 78 := by
  have total := z.full_value x
  have one (p : Edge) (hp : p ∈ z.F) :
      (if x ∈ p then 1 else 0) ≤ ∑ q ∈ z.G, extra q p := by
    split
    · next xp => exact (card_pos.mpr ⟨x,mem_inter.mpr ⟨xp,h⟩⟩).trans_le (z.triple_row p hp)
    · exact Nat.zero_le _
  by_cases em : star z.F x = ∅
  · left;simpa [load,em] using total
  right
  have eq : (∑ p ∈ z.F, if x ∈ p then 1 else 0) = ∑ p ∈ z.F, ∑ q ∈ z.G, extra q p := by
    refine le_antisymm (sum_le_sum one) ?_
    rw [sum_comm,← sum_filter,sum_const,smul_eq_mul,mul_one]
    exact low.trans (card_pos.mpr (nonempty_iff_ne_empty.mpr em))
  have all := (sum_eq_sum_iff_of_le one).mp eq
  have same : load z.F z.w x = z.payment := by
    rw [load,star,sum_filter,payment]
    unfold tipCost
    rw [sum_comm]
    apply sum_congr rfl
    intro p hp
    rw [← sum_mul,← Nat.cast_sum,← all p hp]
    split <;> simp
  linarith

theorem clear (U : Edge) (small : U.card + z.uses ≤ 2) :
    ∃ x ∈ z.triples, x ∉ U ∧ load z.G z.w x = 78 := by
  have find : ∃ x ∈ z.triples \ U, star z.F x = ∅ := by
    by_contra! no
    have low := sum_le_sum (s := z.triples \ U) (fun x hx =>
      show 1 ≤ deg z.F x from card_pos.mpr (no x hx))
    rw [sum_const,smul_eq_mul,mul_one] at low
    have up := low.trans ((sum_le_sum_of_subset sdiff_subset).trans z.triple_pay)
    have b := le_card_sdiff U z.triples
    have three := z.three
    unfold uses at small
    omega
  obtain ⟨x,hx,em⟩ := find
  refine ⟨x,(mem_sdiff.mp hx).1,(mem_sdiff.mp hx).2,?_⟩
  simpa [load,em] using z.full_value x

theorem away (U : Edge) (small : U.card ≤ 2) :
    ∃ x ∈ z.triples, x ∉ U := by
  by_contra! no
  have sub : z.triples ⊆ U := fun _ h => no _ h
  have := card_le_card sub
  have := z.three
  omega

theorem pair_small {a b : Edge} (ne : a ≠ b) (zero : extra a b = 0) :
    (a ∩ b).card ≤ 1 := by rw [extra,ite_eq_right ne] at zero; omega

theorem two_small {a b c d : Edge} (ab : a ≠ b) (cd : c ≠ d)
    (a0 : extra a b = 0) (c0 : extra c d = 0) :
    ((a ∩ b) ∪ (c ∩ d)).card ≤ 2 :=
  (card_union_le _ _).trans (Nat.add_le_add (pair_small ab a0) (pair_small cd c0))

end Stars15.Frame78
