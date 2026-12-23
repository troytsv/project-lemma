module

public import Lemma031.OriginalMass47

@[expose] public section

open Finset
namespace Stars15.Envelope

/-- All members of triples s F contain the same three active sites. -/
theorem Rows.shared {s F : Family} (h : Rows F) (sub : F ⊆ s)
    (hi : ∀ p ∈ s, ∀ q ∈ s, (p ∩ q).Nonempty) {x : Site} (dx : deg F x = 4)
    {p q : Edge} (hp : p ∈ triples s F) (hq : q ∈ triples s F) :
    active F ∩ p = active F ∩ q := by
  obtain ⟨ps,pc⟩ := mem_filter.mp hp
  obtain ⟨qs,qc⟩ := mem_filter.mp hq
  exact h.unique_triple dx pc (trim_hits (fun r hr => hi p ps r (sub hr)))
    qc (trim_hits (fun r hr => hi q qs r (sub hr)))

/-- A candidate degree-four centre on nine actual rows, at density above 10/3.
    The family may contain unused types. -/
structure Hub (s F : Family) (w : Edge → ℝ) (k : ℝ) (x : Site) : Prop where
  hit : ∀ p ∈ s, ∀ q ∈ s, (p ∩ q).Nonempty
  pos : ∀ p ∈ s, 0 ≤ w p
  cap : ∀ i, load s w i ≤ k
  cp : 0 < k
  dense : 10*k < 3 * ∑ p ∈ s, w p
  real : F ⊆ s
  rows : Rows F
  dx : deg F x = 4

namespace Hub

variable {s F : Family} {w : Edge → ℝ} {k : ℝ} {x : Site} (h : Hub s F w k x)
include h

theorem many : 4 * (∑ p ∈ s, w p) ≤ 13*k + ∑ q ∈ triples s F, w q := by
  have a := h.rows.triple_mass h.real h.hit h.pos h.cap
  rw [h.rows.thirteen h.dx] at a
  norm_num at a
  exact a

theorem witness : (triples s F).Nonempty := by
  by_contra none
  have a := h.many
  rw [not_nonempty_iff_eq_empty.mp none,sum_empty] at a
  linarith [h.dense,h.cp]

theorem no_cover_four {p : Edge} (pt : p ∈ triples s F)
    {r : Edge} (rs : r ∈ s) (incl : active F ∩ p ⊆ r) : 5 ≤ r.card := by
  have cost := extra_cap h.hit h.pos h.cap rs (show triples s F ⊆ s from filter_subset _ _) 2 (by
    intro q qt
    have sub : active F ∩ p ⊆ r ∩ q := by
      intro y hy
      have yq : y ∈ active F ∩ q := h.rows.shared h.real h.hit h.dx pt qt ▸ hy
      exact mem_inter.mpr ⟨incl hy,(mem_inter.mp yq).2⟩
    exact (mem_filter.mp pt).2.ge.trans (card_le_card sub))
  norm_num at cost
  by_contra! small
  have bound : (r.card : ℝ) ≤ 4 := by exact_mod_cast (show r.card ≤ 4 by omega)
  linarith [mul_le_mul_of_nonneg_right bound h.cp.le,h.dense,h.many]

theorem centres {C : Edge} (ct : C ∈ triples s F) :
    ∀ z ∈ active F ∩ C, deg F z = 4 := by
  let J := active F ∩ C
  have jc : J.card = 3 := (mem_filter.mp ct).2
  have meet : ∀ p ∈ F, (J ∩ p).Nonempty :=
    trim_hits (fun p hp => h.hit C (mem_filter.mp ct).1 p (h.real hp))
  have xj := h.rows.forced h.dx jc meet
  intro z zj
  by_contra neq
  have xz : x ≠ z := fun e => neq (e ▸ h.dx)
  have ze : z ∈ J.erase x := mem_erase.mpr ⟨xz.symm,zj⟩
  obtain ⟨y,hy⟩ := card_pos.mp (show 0 < ((J.erase x).erase z).card by
    rw [card_erase_of_mem ze,card_erase_of_mem xj,jc]; decide)
  obtain ⟨yz,ye⟩ := mem_erase.mp hy
  obtain ⟨yx,yj⟩ := mem_erase.mp ye
  have eq : ({x,y,z} : Edge) = J := by
    apply eq_of_subset_of_card_le
    · exact insert_subset xj (insert_subset yj (singleton_subset_iff.mpr zj))
    · simp [jc,xz,yx.symm,yz]
  have le := h.rows.degree_cap z
  have hit' : ∀ p ∈ F, (({x,y,z} : Edge) ∩ p).Nonempty := by rw [eq]; exact meet
  obtain ⟨_,_,p,pf,xp,yp,zp⟩ := h.rows.rigid h.dx yx.symm xz yz (by omega) hit'
  have inc : J ⊆ p := by
    rw [← eq]
    exact insert_subset xp (insert_subset yp (singleton_subset_iff.mpr zp))
  have bad := h.no_cover_four ct (h.real pf) inc
  rw [h.rows.four p pf] at bad
  contradiction

end Hub

end Stars15.Envelope
