module

public import Lemma031.Centre78

@[expose] public section

open Finset
namespace Stars15.Envelope

namespace Hub
variable {s F : Family} {w : Edge → ℝ} {k : ℝ} {x : Site} (h : Hub s F w k x)
include h

/-- A centre on p meets the three other sites of p in its four rows. -/
theorem twelve {p : Edge} (ps : p ∈ s) (activeP : p ⊆ active F)
    (four : p.card = 4) : 12 ≤ ∑ r ∈ F, (r ∩ p).card := by
  obtain ⟨C,ct⟩ := h.witness
  obtain ⟨y,hy⟩ := h.hit p ps C (mem_filter.mp ct).1
  obtain ⟨yp,yc⟩ := mem_inter.mp hy
  have dy : deg F y = 4 := h.centres ct _ (mem_inter.mpr ⟨activeP yp,yc⟩)
  have size : (star F y).card = 4 := dy
  have rest : (F \ star F y).card = 5 := by
    rw [card_sdiff_of_subset (show star F y ⊆ F from filter_subset _ _),size,h.rows.nine]
  have pay (r : Edge) (hr : r ∈ F \ star F y) : 1 ≤ (p ∩ r).card :=
    card_pos.mpr (h.hit p ps r (h.real (mem_sdiff.mp hr).1))
  have low := sum_le_sum pay
  rw [sum_const,smul_eq_mul,rest] at low
  have once (z : Site) (hz : z ∈ p.erase y) : freq F y z = 1 :=
    h.rows.star_full dy (activeP (mem_erase.mp hz).2) (mem_erase.mp hz).1
  simp_rw [inter_comm _ p]
  rw [← sum_sdiff (show star F y ⊆ F from filter_subset _ _),star_incidence,
    ← add_sum_erase p _ yp,freq_self_row,dy,sum_congr rfl once,sum_const,smul_eq_mul,
    card_erase_of_mem yp,four]
  omega

/-- Charge six for an active label and three for an inactive one, then
    one more for each of the nine rows incident with the label. -/
theorem unit (p : Edge) (ps : p ∈ s) :
    36 ≤ 3*p.card + 3*(active F ∩ p).card + ∑ r ∈ F, (r ∩ p).card := by
  have hit := fun r hr => h.hit p ps r (h.real hr)
  have activeP := h.rows.three_min hit
  have large := card_le_card (show active F ∩ p ⊆ p from inter_subset_right)
  have nine := sum_le_sum (s := F) (fun r hr =>
    show 1 ≤ (r ∩ p).card from card_pos.mpr (h.hit r (h.real hr) p ps))
  rw [sum_const,smul_eq_mul,h.rows.nine] at nine
  by_cases few : (active F ∩ p).card = 3
  · have ct : p ∈ triples s F := mem_filter.mpr ⟨ps,few⟩
    have up := h.no_cover_four ct ps inter_subset_right
    have le := sum_le_sum_of_subset (f := deg F) (show active F ∩ p ⊆ p from inter_subset_right)
    rw [sum_congr rfl (h.centres ct),sum_const,smul_eq_mul,few] at le
    rw [few]
    simp_rw [inter_comm _ p]
    rw [Inverse.incidences_one]
    omega
  by_cases big : 5 ≤ p.card
  · omega
  have eq : active F ∩ p = p := eq_of_subset_of_card_le inter_subset_right (by omega)
  have c := h.twelve ps (inter_eq_right.mp eq) (by omega)
  omega

theorem impossible : False := by
  have each (p : Edge) (ps : p ∈ s) :
      36*w p ≤ 3*((univ ∩ p).card:ℝ)*w p + 3*((active F ∩ p).card:ℝ)*w p +
        ∑ r ∈ F, ((r ∩ p).card:ℝ)*w p := by
    rw [univ_inter,← sum_mul,← add_mul,← add_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast h.unit p ps) (h.pos p ps)
  have bill := sum_le_sum each
  simp only [sum_add_distrib] at bill
  rw [← mul_sum, sum_comm (s := s) (t := F)] at bill
  have all := total_cap h.cap univ
  have act := total_cap h.cap (active F)
  have tops := sum_le_sum (s := F) (fun r _ => total_cap h.cap r)
  rw [sum_congr rfl (show ∀ r ∈ F, (r.card:ℝ)*k = 4*k by
    intro r hr; rw [h.rows.four r hr];norm_num),sum_const,nsmul_eq_mul,h.rows.nine] at tops
  rw [card_univ,Fintype.card_fin] at all
  rw [h.rows.thirteen h.dx] at act
  simp only [mul_assoc,← mul_sum,univ_inter] at bill
  norm_num at all act tops
  linarith [h.dense]

end Hub

theorem rowDegrees {s F : Family} {w : Edge → ℝ} {k : ℝ}
    (hi : ∀ p ∈ s, ∀ q ∈ s, (p ∩ q).Nonempty)
    (pos : ∀ p ∈ s, 0 ≤ w p) (cap : ∀ i, load s w i ≤ k)
    (cp : 0 < k) (dense : 10*k < 3 * ∑ p ∈ s, w p) (sub : F ⊆ s)
    (rows : Rows F) (x : Site) : deg F x ≤ 3 := by
  have u := rows.degree_cap x
  by_contra! bad
  have h : Hub s F w k x := ⟨hi,pos,cap,cp,dense,sub,rows,by omega⟩
  exact h.impossible

end Stars15.Envelope

namespace Stars15.Small

/-- A version with the dimensions and intersection numbers written out. -/
theorem degree_bound (s F : Family) (w : Edge → ℝ) (k : ℝ)
    (hi : ∀ p ∈ s, ∀ q ∈ s, (p ∩ q).Nonempty)
    (nn : ∀ p ∈ s, 0 ≤ w p) (loads : ∀ i, load s w i ≤ k)
    (cp : 0 < k) (big : 10*k < 3 * ∑ p ∈ s, w p)
    (sub : F ⊆ s) (num : F.card = 9) (sz : ∀ p ∈ F, p.card = 4)
    (lin : ∀ p ∈ F, ∀ q ∈ F, p ≠ q → (p ∩ q).card = 1)
    (i : Site) : deg F i ≤ 3 :=
  Envelope.rowDegrees hi nn loads cp big sub ⟨num,sz,lin⟩ i

end Stars15.Small
