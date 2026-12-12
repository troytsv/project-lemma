import Bounds47

open Finset
namespace Stars15.Wide

-- Generalize the incidence count in Outside47 to any four quints among the highs.
private theorem subset_row47 (A : Family) (p : Edge) :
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
private theorem subset_triple47 (z : Wide) (A : Family) (sub : A ⊆ z.G) (h : A.card = 4)
    (quints : ∀ q ∈ A, q.card = 5) (cover : ∀ x, (star A x).Nonempty) :
    ∃ x, 3 ≤ deg A x := by
  by_contra! no
  have total : (∑ x, deg A x) = 20 := by
    rw [subset_row47]
    simp only [univ_inter]
    rw [sum_congr rfl quints]
    simp [h]
  have small (x : Site) : deg A x * deg A x + 2 ≤ 3 * deg A x := by
    have lo : 0 < deg A x := card_pos.mpr (cover x)
    have hi := no x
    interval_cases deg A x <;> decide
  have low (p) (hp : p ∈ A) : 8 ≤ ∑ x ∈ p, deg A x := by
    have atLeast (q) (hq : q ∈ A.erase p) : 1 ≤ (p ∩ q).card :=
      card_pos.mpr (z.hi p (z.high_in (sub hp)) q (z.high_in (sub (mem_of_mem_erase hq))))
    have lower := sum_le_sum atLeast
    simp only [sum_const,smul_eq_mul,mul_one,card_erase_of_mem hp,h] at lower
    rw [subset_row47,← sum_erase_add A (fun q => (p ∩ q).card) hp,inter_self,quints p hp]
    omega
  have double : (∑ x, deg A x * deg A x) = ∑ p ∈ A, ∑ x ∈ p, deg A x := by
    calc
      _ = ∑ x : Site, ∑ p ∈ A, if x ∈ p then deg A x else 0 := by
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

/-- A row lighter than the high-load floor cannot cover a site by itself.
Thus the four remaining quints cover all sites, three share one site, and
the fourth contributes at most its own quint cap above that site's load. -/
theorem missing47 (z : Wide) (cap : z.C = 93/4) (c : z.G.card = 5)
    (low : ∀ x, 39/8 ≤ load z.G z.w x) (p : Edge) (hp : p ∈ z.G)
    (quints : ∀ q ∈ z.G.erase p, q.card = 5) :
    39/8 ≤ z.w p ∨ z.H - z.w p ≤ z.C + 153/16 - z.delta/4 := by
  by_cases big : 39/8 ≤ z.w p
  · exact Or.inl big
  right
  let A := z.G.erase p
  have sub : A ⊆ z.G := erase_subset _ _
  have card : A.card = 4 := by rw [show A = z.G.erase p by rfl,card_erase_of_mem hp,c]
  have cover (x : Site) : (star A x).Nonempty := by
    by_contra none
    have only : star z.G x ⊆ {p} := by
      intro q hq
      obtain ⟨qg,xq⟩ := mem_filter.mp hq
      apply mem_singleton.mpr
      by_contra ne
      exact none ⟨q,mem_filter.mpr ⟨mem_erase.mpr ⟨ne,qg⟩,xq⟩⟩
    have bound : load z.G z.w x ≤ ∑ q ∈ ({p} : Family), z.w q :=
      sum_le_sum_of_subset_of_nonneg only (fun q hq _ =>
        z.hw q (z.high_in (singleton_subset_iff.mpr hp hq)))
    rw [sum_singleton] at bound
    exact big ((low x).trans bound)
  obtain ⟨x,hx⟩ := subset_triple47 z A sub card quints cover
  let U := star A x
  have inc : U ⊆ A := filter_subset _ _
  have high : (∑ q ∈ U, z.w q) ≤ z.C := by
    have le : U ⊆ star z.s x := by
      intro q hq
      obtain ⟨qa,xq⟩ := mem_filter.mp hq
      exact mem_filter.mpr ⟨z.high_in (sub qa),xq⟩
    exact (sum_le_sum_of_subset_of_nonneg le (fun q hq _ => z.hw q (mem_filter.mp hq).1)).trans
      (z.hc x)
  have size : ((A \ U).card:ℝ) ≤ 1 := by
    have h : 3 ≤ U.card := hx
    have := card_sdiff_add_card_eq_card inc
    exact_mod_cast (show (A \ U).card ≤ 1 by omega)
  have single (q : Edge) (hq : q ∈ A \ U) : z.w q ≤ 153/16-z.delta/4 := by
    have qa := (mem_sdiff.mp hq).1
    linarith only [z.five_cap47 cap q (sub qa) (quints q qa)]
  have last := sum_le_sum single
  rw [sum_const,nsmul_eq_mul] at last
  have pos : 0 ≤ 153/16-z.delta/4 := by
    obtain ⟨q,hq⟩ := card_pos.mp (show 0 < A.card by omega)
    linarith only [z.hw q (z.high_in (sub hq)),z.five_cap47 cap q (sub hq) (quints q hq)]
  have miss := last.trans (mul_le_of_le_one_left pos size)
  have total : z.w p + ∑ q ∈ A, z.w q = z.H := add_sum_erase z.G z.w hp
  have split : (∑ q ∈ A \ U, z.w q) + (∑ q ∈ U, z.w q) = ∑ q ∈ A, z.w q :=
    sum_sdiff inc
  linarith only [split,high,miss,total]

end Stars15.Wide
