module

public import Lemma031.QuintFrame

@[expose] public section

open Finset
namespace Stars15.Envelope

namespace Aff
variable {F Q : Family} {w : Edge → ℕ} (h : Aff F Q w)
include h

theorem meet {D : Edge} (d : LineClass F D) {x : Site} (xa : x ∈ active F)
    (xd : x ∉ D) {y : Site} (yd : y ∈ D) : freq F x y = 1 :=
  (h.rows.outside d.2 xd).2 ((h.rows.three h.cap xa).trans d.1.symm) y yd

theorem single {D : Edge} (d : LineClass F D) {x y : Site} (xd : x ∈ D)
    (yd : y ∈ D) {r : Edge} (rf : r ∈ F) (xr : x ∈ r) (yr : y ∈ r) : x = y :=
  card_le_one.mp ((h.rows.triple_exact h.cap d.1 d.2).2 r rf).le
    x (mem_inter.mpr ⟨xd,xr⟩) y (mem_inter.mpr ⟨yd,yr⟩)

theorem two {p : Edge} (pq : p ∈ Q) (r : Edge) (rf : r ∈ F) :
    (p ∩ r).card ≤ 2 := by
  by_contra! gt
  have eq : (p ∩ r).card = 3 := le_antisymm (h.high p pq r rf) gt
  have miss : ¬ r ⊆ p := fun sub => by rw [inter_eq_right.mpr sub,h.rows.four r rf] at eq; omega
  obtain ⟨y,hy⟩ := sdiff_nonempty.mpr miss
  obtain ⟨yr,yp⟩ := mem_sdiff.mp hy
  have ya : y ∈ active F := mem_filter.mpr ⟨mem_univ _,card_pos.mpr ⟨r,mem_filter.mpr ⟨rf,yr⟩⟩⟩
  have hit := trim_hits (h.low p pq)
  let A := active F ∩ p
  have lo (t : Edge) (ht : t ∈ star F y) : 1 ≤ (A ∩ t).card :=
    card_pos.mpr (hit t (mem_filter.mp ht).1)
  have ar : r ∈ star F y := mem_filter.mpr ⟨rf,yr⟩
  have low := sum_le_sum (s := (star F y).erase r) (fun t ht => lo t (mem_erase.mp ht).2)
  have rr : A ∩ r = p ∩ r := by
    rw [show A = active F ∩ p from rfl,inter_assoc,inter_eq_right.mpr]
    exact fun z hz => mem_filter.mpr ⟨mem_univ _,card_pos.mpr
      ⟨r,mem_filter.mpr ⟨rf,(mem_inter.mp hz).2⟩⟩⟩
  have sy : (star F y).card = 3 := h.rows.three h.cap ya
  rw [sum_const,smul_eq_mul,card_erase_of_mem ar,sy] at low
  have b := star_incidence F y A
  rw [← add_sum_erase _ _ ar,rr,eq] at b
  have up (z : Site) (hz : z ∈ A) : freq F y z ≤ 1 :=
    h.rows.pair_le (fun e => yp (e ▸ (mem_inter.mp hz).2))
  have c := sum_le_sum up
  rw [sum_const,smul_eq_mul] at c
  have sub : A ⊆ p := inter_subset_right
  have size := card_le_card sub
  rw [h.five p pq] at size
  have ap := eq_of_subset_of_card_le sub (by rw [h.five p pq]; omega)
  obtain ⟨t,tt,yt⟩ := h.through ya
  obtain ⟨z,hz⟩ := h.hit p pq t (mem_filter.mp tt).1
  obtain ⟨zp,zt⟩ := mem_inter.mp hz
  have za : z ∈ A := ap.symm ▸ zp
  have one := (sum_eq_sum_iff_of_le up).mp (by rw [sum_const,smul_eq_mul]; omega) z za
  obtain ⟨u,hu⟩ := card_pos.mp (show 0 < freq F y z by omega)
  obtain ⟨uy,zu⟩ := mem_filter.mp hu
  exact yp ((h.single (h.classOf tt) (mem_inter.mpr ⟨(mem_inter.mp za).1,zt⟩)
    (mem_inter.mpr ⟨ya,yt⟩) (mem_filter.mp uy).1 zu (mem_filter.mp uy).2) ▸ zp)

theorem full {p : Edge} (pq : p ∈ Q) :
    ∃ D, LineClass F D ∧ D ⊆ p := by
  let A := active F ∩ p
  let m := fun r : Edge => (A ∩ r).card
  have old : A ⊆ active F := inter_subset_left
  have ap : A ⊆ p := inter_subset_right
  have size := (card_le_card ap).trans (h.five p pq).le
  by_cases three : A.card = 3
  · exact ⟨A,⟨three,trim_hits (h.low p pq)⟩,ap⟩
  have min : 3 ≤ A.card := h.min3 pq
  have bound (r : Edge) (rf : r ∈ F) : (m r)*m r + 2 ≤ 3*m r := by
    have l : 0 < m r := card_pos.mpr (trim_hits (h.low p pq) r rf)
    have u : m r ≤ 2 := (card_le_card (inter_subset_inter ap (Subset.refl r))).trans (h.two pq r rf)
    interval_cases m r <;> decide
  have upper := sum_le_sum bound
  rw [sum_add_distrib,sum_const,smul_eq_mul,h.rows.nine,←mul_sum] at upper
  have val : (∑ r ∈ F, m r) = A.card * 3 := by
    unfold m
    rw [Inverse.incidences_one,sum_congr rfl (fun x hx => h.rows.three h.cap (old hx)),sum_const,smul_eq_mul]
  rw [val] at upper
  by_contra! bad
  have lb (x : Site) (xa : x ∈ A) : A.card + 1 ≤ ∑ r ∈ star F x, m r := by
    obtain ⟨t,tt,xt⟩ := h.through (old xa)
    let D := active F ∩ t
    have d : LineClass F D := h.classOf tt
    have xd : x ∈ D := mem_inter.mpr ⟨old xa,xt⟩
    have small : (A ∩ D).card < 3 := by
      by_contra! big
      have eq := eq_of_subset_of_card_le (show A ∩ D ⊆ D from inter_subset_right) (d.1.le.trans big)
      exact bad D d (eq ▸ (show A ∩ D ⊆ p from inter_subset_left.trans ap))
    have n := sum_le_sum (s := A \ D) (fun y hy =>
      show 1 ≤ freq F x y by
        have yy := mem_sdiff.mp hy
        simpa only [ite_eq_right yy.2] using
          (show (if y ∈ D then 0 else 1) ≤ freq F x y by
            have u := h.meet d (old yy.1) yy.2 xd
            have e : freq F x y = freq F y x := by
              unfold freq deg star
              rw [filter_filter,filter_filter]
              simp only [and_comm]
            rw [e,u,ite_eq_right yy.2]))
    have subs : A \ D ⊆ A.erase x := fun y hy => mem_erase.mpr
      ⟨fun e => (mem_sdiff.mp hy).2 (e.symm ▸ xd),(mem_sdiff.mp hy).1⟩
    have a := n.trans (sum_le_sum_of_subset subs)
    rw [sum_const,smul_eq_mul] at a
    have := card_sdiff_add_card_inter A D
    unfold m
    rw [star_incidence,←add_sum_erase A _ xa,freq_self_row,h.rows.three h.cap (old xa)]
    omega
  have ls := sum_le_sum lb
  rw [sum_const,smul_eq_mul,←Inverse.incidences] at ls
  change A.card * (A.card+1) ≤ ∑ r ∈ F, m r*m r at ls
  have cases : A.card = 4 ∨ A.card = 5 := by omega
  rcases cases with eq|eq <;> rw [eq] at ls upper <;> omega

end Aff
end Stars15.Envelope
