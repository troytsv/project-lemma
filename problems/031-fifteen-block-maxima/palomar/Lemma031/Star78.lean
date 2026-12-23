module

public import Lemma031.Inc78

@[expose] public section

open Finset
namespace Stars15.Frame78
variable (z : Frame78)

theorem split_d {A : Family} (a : A ⊆ z.F) : z.D (z.F \ A) + z.D A = z.D z.F :=
  sum_sdiff a

private theorem linear_high {A : Family} {x : Site} (a : A ⊆ star z.F x)
    (l : Linear78 A) (size : A.card = 4) :
    2 * load z.G z.w x ≤ z.highCost A := by
  unfold highCost
  rw [sum_comm]
  change 2 * (∑ q ∈ z.G.filter (fun q => x ∈ q), z.w q) ≤ _
  rw [sum_filter,mul_sum]
  apply sum_le_sum
  intro q hq
  rw [← sum_mul,← Nat.cast_sum]
  have n := z.hw q (z.high_in hq)
  split
  next hx => exact mul_le_mul_of_nonneg_right (by exact_mod_cast z.high_two a l size q hq hx) n
  next => simpa using mul_nonneg (Nat.cast_nonneg (α := ℝ) (∑ p ∈ A, extra p q)) n

theorem price_omitting {A : Family} {x : Site} (a : A ⊆ star z.F x)
    {p : Edge} (hp : p ∈ z.F) :
    ((∑ q ∈ A, extra q p : ℕ) : ℝ)*z.w p + z.highCost A +
    (A.card:ℝ)*z.slack x ≤ 3*z.D A := by
  have out : p ∉ z.G := disjoint_left.mp z.disj_parts hp
  have sub : insert p z.G ⊆ z.s := insert_subset (z.in_s hp) (filter_subset _ _)
  unfold highCost D
  rw [Nat.cast_sum,sum_mul,← nsmul_eq_mul,← sum_const,← sum_add_distrib,← sum_add_distrib,mul_sum]
  apply sum_le_sum
  intro q hq
  rw [← sum_insert out (f := fun r => (extra q r:ℝ)*z.w r)]
  exact le_trans (add_le_add (sum_le_sum_of_subset_of_nonneg sub
    (fun r hr _ => z.extra_nn q r hr)) le_rfl) (z.charge_slack x q (a hq))

theorem repeated_full {A : Family} (a : A ⊆ z.F) {p : Edge} (hp : p ∈ A)
    (ne : 0 < ∑ q ∈ A, extra q p) :
    ((∑ q ∈ A, extra q p : ℕ) : ℝ)*z.w p < z.repeatCost A := by
  have someQ : ∃ q ∈ A, 0 < extra q p := by
    by_contra! bad
    have := sum_eq_zero (s := A) (fun q hq => Nat.eq_zero_of_le_zero (bad q hq))
    omega
  obtain ⟨q,hq,eq⟩ := someQ
  have dif : q ≠ p := by rintro rfl; simp [extra] at eq
  unfold repeatCost
  rw [sum_comm,← add_sum_erase A (fun r => ∑ i ∈ A, (extra i r:ℝ)*z.w r) hp,← sum_mul,← Nat.cast_sum]
  refine lt_add_of_pos_right _ ?_
  have pos : 0 < (extra p q:ℝ)*z.w q :=
    mul_pos (by exact_mod_cast (show 0 < extra p q by rw [ef]; exact eq)) (z.pos q (z.in_s (a hq)))
  refine lt_of_lt_of_le pos ?_
  refine le_trans (single_le_sum (f := fun i => (extra i q:ℝ)*z.w q)
    (fun i _ => z.extra_nn i q (z.in_s (a hq))) hp) ?_
  exact single_le_sum (f := fun r => ∑ i ∈ A, (extra i r:ℝ)*z.w r)
    (fun r hr => sum_nonneg fun i _ => z.extra_nn i r (z.in_s (a (mem_erase.mp hr).2)))
    (mem_erase.mpr ⟨dif,hq⟩)

/-- A fifth row at a linear star would have to weigh both at least
and strictly less than 21/2 if the local deficit were at most 53/2. -/
theorem star_five {A : Family} {x : Site} (a : A ⊆ star z.F x)
    (l : Linear78 A) (size : A.card = 4) (five : deg z.F x = 5) :
    53/2 < z.D (star z.F x) := by
  by_contra! small
  have sd : (star z.F x \ A).card = 1 := by
    rw [card_sdiff_of_subset a,size]; unfold deg at five; omega
  obtain ⟨p,e⟩ := card_eq_one.mp sd
  have pm : p ∈ star z.F x \ A := by rw [e];simp
  obtain ⟨hp,pn⟩ := mem_sdiff.mp pm
  have ae : (star z.F x).erase p = A := by
    ext q
    rw [mem_erase]
    constructor
    · rintro ⟨ne,hq⟩
      by_contra bad
      have c : q ∈ star z.F x \ A := mem_sdiff.mpr ⟨hq,bad⟩
      rw [e,mem_singleton] at c
      contradiction
    · exact fun k => ⟨by rintro rfl; exact pn k,a k⟩
  have pf := (z.petals_mem.mp hp).1
  have pos := z.pos p (z.in_s pf)
  have total := z.high_load x
  norm_num [five] at total
  have slack := z.slack_nonneg x
  have paid := z.price_omitting a pf
  have high := z.linear_high a l size
  have d : z.D (star z.F x) = (17-z.w p)+z.D A := by rw [D,← add_sum_erase _ _ hp,ae];rfl
  let n := ∑ q ∈ A, extra q p
  have eq : (∑ q ∈ star z.F x, extra q p) = n := by
    rw [← add_sum_erase _ _ hp,ae,show extra p p = 0 by simp [extra],zero_add]
  have cc := star_lost z.F x
  rw [ordered_erase _ p hp,ae,or_zero l,eq] at cc
  have low := z.five_loss x five (by linarith)
  rw [size] at paid
  norm_num only at paid
  have nb : n ≤ 2 := by
    by_contra! bad
    have v : (3:ℝ) ≤ n := by exact_mod_cast (show 3 ≤ n by omega)
    unfold n at v
    linarith [mul_le_mul_of_nonneg_right v pos.le]
  have two : n = 2 := by omega
  have higher := z.high_lower x 3 (by omega)
  have core := z.repeated_full (A := star z.F x) (filter_subset _ _) hp (by rw [eq,two];decide)
  rw [eq,two] at core
  have pay := z.pay_slack x
  unfold n at two
  rw [two] at paid
  norm_num [five] at core paid higher pay
  linarith

theorem no_eight
    (bounds : z.F.card = 9 ∧ z.D z.F ≤ 18 ∨ z.F.card = 10 ∧ z.D z.F ≤ 35 ∨
      z.F.card = 11 ∧ z.D z.F ≤ 299/8)
    (maxf : ∀ x, deg z.F x ≤ 5) {B : Family} (b : B ⊆ z.F)
    (l : Linear78 B) : B.card ≤ 7 := by
  by_contra! large
  have b8 := z.no_nine b l
  have hi := (z.valid B (b.trans (filter_subset _ _)) (fun _ h => z.size_F (b h)) l).2
    (by omega)
  push Not at hi
  obtain ⟨x,hi⟩ := hi
  obtain ⟨A,a,size⟩ := exists_subset_card_eq (show 4 ≤ (star B x).card from hi)
  have a' : A ⊆ star z.F x := a.trans (filter_subset_filter _ b)
  have sub := a.trans (show star B x ⊆ B from filter_subset _ _)
  have lin : Linear78 A := fun p hp q hq => l p (sub hp) q (sub hq)
  let m := z.F.card - deg z.F x - 4
  have t : 9 ≤ z.F.card ∧ z.F.card ≤ 11 := by rcases bounds with h|h|h <;> omega
  have le := maxf x
  have ge : 4 ≤ deg z.F x := size ▸ card_le_card a'
  have count : 4 + deg z.F x + m = z.F.card := by unfold m; omega
  have out := z.deficit_floor (A := z.F \ star z.F x) sdiff_subset (z.misses_off a' lin size count.le)
    (by omega)
  have eq := z.split_d (A := star z.F x) (filter_subset _ _)
  have e : 4 + (deg z.F x:ℝ) + m = z.F.card := by exact_mod_cast count
  rcases (show deg z.F x = 4 ∨ deg z.F x = 5 by omega) with four|five
  · have set := eq_of_subset_of_card_le a' (show (star z.F x).card ≤ A.card by rw [size]; exact four.le)
    have low := star_lost z.F x
    rw [← set,or_zero lin] at low
    have bound := z.four_zero x four (by omega)
    rw [four] at e
    rcases bounds with ⟨c,g⟩|⟨c,g⟩|⟨c,g⟩ <;> norm_num [c] at e <;> linarith only [g,e,out,eq,bound]
  · have bound := z.star_five a' lin size five
    rw [five] at e
    rcases bounds with ⟨c,g⟩|⟨c,g⟩|⟨c,g⟩ <;> norm_num [c] at e <;> linarith only [g,e,out,eq,bound]

end Stars15.Frame78
