import Frame15
import Count15
import Star15

open Finset
namespace Stars15.Inverse

private theorem incident_sum (z : Model) (p : Edge) :
    (∑ x ∈ p, load z.s z.w x) = ∑ q ∈ z.s, ((p ∩ q).card : ℝ) * z.w q := by
  simp only [load, star, sum_filter]
  rw [sum_comm]
  apply sum_congr rfl
  intro q _
  rw [← sum_filter, filter_mem_eq_inter, sum_const, nsmul_eq_mul]

private theorem capacity (z : Model) (p : Edge) :
    (∑ q ∈ z.s, ((p ∩ q).card : ℝ) * z.w q) ≤ (p.card : ℝ) * 24 := by
  rw [← incident_sum, ← nsmul_eq_mul, ← sum_const]
  exact sum_le_sum fun x _ => z.hc x

private theorem at_least_four (z : Model) (p : Edge) (hp : p ∈ z.s) :
    4 ≤ p.card := by
  have bound : (∑ q ∈ z.s, z.w q) ≤ (p.card : ℝ) * 24 := by
    refine le_trans ?_ (capacity z p)
    apply sum_le_sum
    intro q hq
    have one : (1 : ℝ) ≤ (p ∩ q).card := by exact_mod_cast card_pos.mpr (z.hi p hp q hq)
    exact le_mul_of_one_le_left (z.hw q hq) one
  by_contra! small
  have three : (p.card : ℝ) ≤ 3 := by exact_mod_cast (show p.card ≤ 3 by omega)
  linarith only [bound, three, z.hm]

/-- Each four can save at most five units against charging every edge at rank five.
Nine fours exhaust all savings, so every term in this bound must be sharp. -/
private theorem sharp (z : Model) (few : z.F.card ≤ 9) :
    z.F.card = 9 ∧ (∑ q ∈ z.s, z.w q) = 81 ∧
    (∀ x, load z.s z.w x = 24) ∧
    (∀ q ∈ z.s, 5 * z.w q = (q.card : ℝ) * z.w q + if q.card = 4 then 5 else 0) := by
  have term (q : Edge) (hq : q ∈ z.s) :
      5 * z.w q ≤ (q.card : ℝ) * z.w q + if q.card = 4 then 5 else 0 := by
    by_cases eq : q.card = 4
    · have nn := z.deficit q (mem_filter.mpr ⟨hq,eq⟩)
      norm_num [eq]
      linarith only [nn]
    · have low := at_least_four z q hq
      have five : (5 : ℝ) ≤ q.card := by exact_mod_cast (show 5 ≤ q.card by omega)
      rw [ite_eq_right eq, add_zero]
      exact mul_le_mul_of_nonneg_right five (z.hw q hq)
  have total := incident_sum z univ
  simp only [univ_inter] at total
  have bound : (∑ x, load z.s z.w x) ≤ 360 := by
    calc
      _ ≤ ∑ _x : Site, (24 : ℝ) := sum_le_sum fun x _ => z.hc x
      _ = _ := by norm_num [Site]
  have bonus : (∑ q ∈ z.s, if q.card = 4 then (5 : ℝ) else 0) = (z.F.card : ℝ) * 5 := by
    rw [← sum_filter, sum_const, nsmul_eq_mul]
    rfl
  have lim : (z.F.card : ℝ) ≤ 9 := by exact_mod_cast few
  have cost := sum_le_sum term
  rw [← mul_sum, sum_add_distrib, bonus, ← total] at cost
  have nine : (z.F.card : ℝ) = 9 := by linarith only [lim, cost, bound, z.hm]
  have mass : (∑ q ∈ z.s, z.w q) = 81 := by linarith only [lim, cost, bound, z.hm]
  have full : (∑ x, load z.s z.w x) = 360 := by linarith only [lim, cost, bound, z.hm]
  refine ⟨by exact_mod_cast nine, mass, ?_, ?_⟩
  · intro x
    have eq : (∑ y, load z.s z.w y) = ∑ _y : Site, (24 : ℝ) := by
      rw [full]
      norm_num [Site]
    exact (sum_eq_sum_iff_of_le (fun y _ => z.hc y)).mp eq x (mem_univ x)
  · apply (sum_eq_sum_iff_of_le term).mp
    rw [← mul_sum, sum_add_distrib, bonus, ← total, full, nine, mass]
    norm_num

private theorem single_meets (z : Model) (pos : ∀ q ∈ z.s, 0 < z.w q)
    (five : ∀ p ∈ z.F, z.w p = 5) (p : Edge) (hp : p ∈ z.F) :
    ∀ q ∈ z.s, p ≠ q → (p ∩ q).card = 1 := by
  obtain ⟨ps, rank⟩ := mem_filter.mp hp
  have term (q : Edge) (hq : q ∈ z.s) :
      z.w q + (if p = q then 15 else 0) ≤ ((p ∩ q).card : ℝ) * z.w q := by
    by_cases eq : p = q
    · subst q
      norm_num [rank, five p hp]
    · rw [ite_eq_right eq, add_zero]
      have one : (1 : ℝ) ≤ (p ∩ q).card := by exact_mod_cast card_pos.mpr (z.hi p ps q hq)
      exact le_mul_of_one_le_left (z.hw q hq) one
  have eq := (sum_eq_sum_iff_of_le term).mp (by
    refine le_antisymm (sum_le_sum term) ?_
    refine (capacity z p).trans ?_
    rw [sum_add_distrib, rank]
    norm_num [ps]
    linarith only [z.hm])
  intro q hq ne
  have h := eq q hq
  rw [ite_eq_right ne, add_zero] at h
  have hit : ((p ∩ q).card : ℝ) = 1 :=
    mul_right_cancel₀ (pos q hq).ne' (by rw [one_mul, ← h])
  exact_mod_cast hit

private theorem frame_degrees (z : Model) (nine : z.F.card = 9)
    (five : ∀ p ∈ z.F, z.w p = 5) (tight : ∀ x, load z.s z.w x = 24)
    (lin : ∀ p ∈ z.F, ∀ q ∈ z.s, p ≠ q → (p ∩ q).card = 1) :
    (old z).card = 12 ∧ ∀ x ∈ old z, deg z.F x = 3 := by
  have four (p : Edge) (hp : p ∈ z.F) : p.card = 4 := (mem_filter.mp hp).2
  have no_extra (p : Edge) (hp : p ∈ z.F) (q : Edge) (hq : q ∈ z.s) : extra p q = 0 := by
    by_cases eq : p = q
    · simp [extra,eq]
    · simp [extra,eq,lin p hp q hq eq]
  have ord : ordered z.F = 0 := sum_eq_zero fun p hp =>
    sum_eq_zero fun q hq => no_extra p hp q (mem_filter.mp hq).1
  have high : z.highCost z.F = 0 := sum_eq_zero fun p hp =>
    sum_eq_zero fun q hq => by rw [no_extra p hp q (mem_filter.mp hq).1, Nat.cast_zero, zero_mul]
  have lost_total := sum_lost z.F four
  rw [ord] at lost_total
  have small (x : Site) : deg z.F x ≤ 3 := by
    by_contra! big
    have lost_x : lost z.F x ≤ ∑ y, lost z.F y :=
      single_le_sum (fun _ _ => Nat.zero_le _) (mem_univ x)
    have h := (z.high_lower x 1 (by omega)).trans (z.high_total x)
    have nn : 0 ≤ load z.G z.w x :=
      sum_nonneg fun q hq => z.hw q (mem_filter.mp (mem_filter.mp hq).1).1
    rw [high,Nat.cast_one,one_mul] at h
    have g0 := le_antisymm h nn
    have fload : load z.F z.w x = (deg z.F x : ℝ) * 5 := by
      unfold load deg
      rw [← nsmul_eq_mul, ← sum_const]
      exact sum_congr rfl fun p hp => five p (mem_filter.mp hp).1
    have part := z.parts x
    rw [tight, g0, add_zero, fload] at part
    have a : (deg z.F x : ℝ) < 5 := by linarith only [part]
    have b : (4 : ℝ) < deg z.F x := by linarith only [part]
    have hi : deg z.F x < 5 := by exact_mod_cast a
    have lo : 4 < deg z.F x := by exact_mod_cast b
    omega
  have sum := sum_deg z.F four
  have sq := ordered_eq z.F four (fun p hp q hq =>
    z.hi p (mem_filter.mp hp).1 q (mem_filter.mp hq).1)
  rw [nine] at sum
  rw [nine,ord] at sq
  have row (x : Site) (_ : x ∈ univ) :
      deg z.F x * deg z.F x ≤ 3 * deg z.F x := Nat.mul_le_mul_right _ (small x)
  have eq := (sum_eq_sum_iff_of_le row).mp (by rw [sq, ← mul_sum, sum]; norm_num)
  have three (x : Site) (hx : x ∈ old z) : deg z.F x = 3 :=
    Nat.eq_of_mul_eq_mul_right (mem_filter.mp hx).2 (eq x (mem_univ x))
  refine ⟨?_,three⟩
  have cnt : (∑ x, deg z.F x) = (old z).card * 3 := by
    calc
      _ = ∑ x ∈ old z, deg z.F x := by
        symm
        apply sum_subset (filter_subset _ _)
        intro x hx out
        exact Nat.eq_zero_of_not_pos fun h => out (mem_filter.mpr ⟨hx,h⟩)
      _ = ∑ _x ∈ old z, 3 := sum_congr rfl three
      _ = _ := by simp
  omega

theorem nine_frame (z : Model) (pos : ∀ q ∈ z.s, 0 < z.w q) (few : z.F.card ≤ 9) :
    Frame z := by
  obtain ⟨nine, mass, tight, term⟩ := sharp z few
  have five (p : Edge) (hp : p ∈ z.F) : z.w p = 5 := by
    obtain ⟨ps, rank⟩ := mem_filter.mp hp
    have h := term p ps
    norm_num [rank] at h
    linarith only [h]
  have high (q : Edge) (hq : q ∈ z.G) : q.card = 5 := by
    obtain ⟨qs, rank⟩ := mem_filter.mp hq
    have h := term q qs
    rw [ite_eq_right (show q.card ≠ 4 by omega),add_zero] at h
    exact_mod_cast (mul_right_cancel₀ (pos q qs).ne' h.symm : (q.card : ℝ) = 5)
  have total : (∑ q ∈ z.G, z.w q) = 36 := by
    have split : (∑ q ∈ z.F, z.w q) + (∑ q ∈ z.G, z.w q) = ∑ q ∈ z.s, z.w q := by
      unfold Model.F Model.G
      rw [sum_filter,sum_filter,← sum_add_distrib]
      apply sum_congr rfl
      intro q hq
      have := at_least_four z q hq
      by_cases eq : q.card = 4
      · simp [eq]
      · simp [eq,show 4 < q.card by omega]
    rw [sum_congr rfl five, sum_const, nsmul_eq_mul, nine, mass] at split
    norm_num at split
    linarith only [split]
  have lin := single_meets z pos five
  obtain ⟨twelve,three⟩ := frame_degrees z nine five tight lin
  exact ⟨nine,twelve,three,five,lin,high,total,pos,tight⟩

#print axioms Stars15.Inverse.nine_frame
end Stars15.Inverse
