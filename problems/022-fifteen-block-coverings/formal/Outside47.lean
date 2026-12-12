import Local47
import Six47

open Finset
namespace Stars15.Wide

/-- A high-free site would need seven fours. If it had six and all
loads were tight, its local deficit would be exactly 27/4. -/
private theorem cover_aux47 (z : Wide) (cap : z.C = 93/4)
    (ss : z.S ≤ 11) (small : z.D z.F < 11) (bound : z.D z.F ≤ 10 ∨ z.S = 0) :
    ∀ x, (star z.G x).Nonempty := by
  intro x
  by_contra no
  have out : star z.G x = ∅ := not_nonempty_iff_eq_empty.mp no
  have five := z.outside_five ss x out
  have loc := z.local_le x
  have site := z.high_load x
  rw [load,out,sum_empty,cap] at site
  rcases (show deg z.F x = 5 ∨ deg z.F x = 6 ∨ 7 ≤ deg z.F x by omega) with f|f|f
  · have pay := z.pay_slack x
    have nn : 0 ≤ z.repeatCost (star z.F x) :=
      sum_nonneg fun _ _ => sum_nonneg fun p hp =>
        mul_nonneg (Nat.cast_nonneg _) (z.hw p (z.in_s (z.petals_mem.mp hp).1))
    norm_num [f] at pay site
    linarith [z.five_local x f,z.high_nonneg (star z.F x)]
  · apply z.no_six_out cap x out f
    rcases bound with weak|zero
    · exact loc.trans weak
    norm_num [f] at site
    linarith [z.slack_le x]
  · have high := z.load_floor x 7 f
    norm_num [cap] at high
    linarith

theorem cover_small47 (z : Wide) (cap : z.C = 93/4) (ss : z.S ≤ 11)
    (small : z.D z.F ≤ 10) : ∀ x, (star z.G x).Nonempty :=
  cover_aux47 z cap ss (by linarith) (Or.inl small)

theorem cover_tight47 (z : Wide) (cap : z.C = 93/4) (tight : ∀ x, load z.s z.w x = z.C)
    (small : z.D z.F < 11) : ∀ x, (star z.G x).Nonempty :=
  cover_aux47 z cap (by rw [z.total_tight tight]; norm_num) small (Or.inr (z.total_tight tight))

-- Count repeated incidences between four-element and five-element types.
private theorem quint_row (A : Family) (p : Edge) :
    (∑ x ∈ p, deg A x) = ∑ q ∈ A, (p ∩ q).card := by
  calc
    _ = ∑ x ∈ p, ∑ q ∈ A, if x ∈ q then 1 else 0 := by simp [deg,star]
    _ = _ := by
      rw [sum_comm]
      apply sum_congr rfl
      intro q _
      simp only [← sum_filter,filter_mem_eq_inter,sum_const,smul_eq_mul,mul_one]

/-- Four intersecting quints covering fifteen sites must share a site
among at least three of them: their degree squares sum to at least 32,
but degrees one and two alone would give 30. -/
private theorem quint_triple (z : Wide) (h : z.G.card = 4)
    (quints : ∀ q ∈ z.G, q.card = 5) (cover : ∀ x, (star z.G x).Nonempty) :
    ∃ x, 3 ≤ deg z.G x := by
  by_contra! no
  have total : (∑ x, deg z.G x) = 20 := by
    rw [quint_row]
    simp only [univ_inter]
    rw [sum_congr rfl quints]
    simp [h]
  have small (x : Site) : deg z.G x * deg z.G x + 2 ≤ 3 * deg z.G x := by
    have lo : 0 < deg z.G x := card_pos.mpr (cover x)
    have hi := no x
    interval_cases deg z.G x <;> decide
  have low (p) (hp : p ∈ z.G) : 8 ≤ ∑ x ∈ p, deg z.G x := by
    have atLeast (q) (hq : q ∈ z.G.erase p) : 1 ≤ (p ∩ q).card :=
      card_pos.mpr (z.hi p (z.high_in hp) q (z.high_in (mem_of_mem_erase hq)))
    have lower := sum_le_sum atLeast
    simp only [sum_const,smul_eq_mul,mul_one,card_erase_of_mem hp,h] at lower
    rw [quint_row,← sum_erase_add z.G (fun q => (p ∩ q).card) hp,inter_self,quints p hp]
    omega
  have double : (∑ x, deg z.G x * deg z.G x) = ∑ p ∈ z.G, ∑ x ∈ p, deg z.G x := by
    calc
      _ = ∑ x : Site, ∑ p ∈ z.G, if x ∈ p then deg z.G x else 0 := by
        apply sum_congr rfl
        intro x _
        rw [← sum_filter,sum_const,smul_eq_mul]
        rfl
      _ = _ := by
        rw [sum_comm]
        simp only [← sum_filter,filter_mem_eq_inter,univ_inter]
  have lb := sum_le_sum low
  have ub := sum_le_sum (s := (univ : Edge)) (fun x _ => small x)
  simp only [sum_add_distrib,← mul_sum,sum_const,smul_eq_mul,card_univ,Fintype.card_fin,
    h,total,double] at lb ub
  omega


theorem quint_out47 (z : Wide) (card : z.G.card = 4)
    (quints : ∀ q ∈ z.G, q.card = 5)
    (big : ∀ q ∈ z.G, z.C < z.H - z.w q) : ∃ x, star z.G x = ∅ := by
  by_contra! no
  obtain ⟨x,hx⟩ := quint_triple z card quints no
  let A := star z.G x
  have sub : A ⊆ z.G := filter_subset _ _
  have limit : (z.G \ A).card ≤ 1 := by
    have h : 3 ≤ A.card := hx
    have := card_sdiff_add_card_eq_card sub
    omega
  have high : load z.G z.w x ≤ z.C := by
    have nn : 0 ≤ load z.F z.w x := sum_nonneg
      (fun q hq => z.hw q (z.in_s (mem_filter.mp hq).1))
    linarith [z.parts x,z.hc x]
  have split : (∑ p ∈ z.G \ A, z.w p) + load z.G z.w x = z.H := sum_sdiff sub
  by_cases all : z.G \ A = ∅
  · obtain ⟨q,hq⟩ := card_pos.mp (show 0 < z.G.card by omega)
    rw [all,sum_empty] at split
    linarith [big q hq,z.hw q (z.high_in hq)]
  have pos := card_pos.mpr (nonempty_iff_ne_empty.mpr all)
  obtain ⟨q,eq⟩ := card_eq_one.mp (show (z.G \ A).card = 1 by omega)
  have hq : q ∈ z.G \ A := by rw [eq]; exact mem_singleton_self q
  rw [eq,sum_singleton] at split
  linarith [big q (mem_sdiff.mp hq).1]

end Stars15.Wide
