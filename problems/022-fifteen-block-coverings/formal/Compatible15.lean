import Lines15
open Finset
namespace Stars15.Inverse.Frame
variable {z : Model} (h : Frame z)
include h

theorem all_old (P : Edge) (size : P.card = 4) (hits : ∀ q ∈ z.s, (P ∩ q).Nonempty) :
    P ⊆ old z := by
  by_contra bad
  have low (p : Edge) (hp : p ∈ z.F) : 1 ≤ (P ∩ p).card :=
    card_pos.mpr (hits p (mem_filter.mp hp).1)
  have a := sum_le_sum low
  have b := h.nine_hits P
  rw [sum_const,smul_eq_mul,h.nine,b] at a
  have c := card_sdiff_add_card_inter P (old z)
  obtain ⟨t,ht⟩ := card_pos.mp (show 0 < (P \ old z).card by
    exact card_pos.mpr (sdiff_nonempty.mpr bad))
  have pos : 0 < (P \ old z).card := card_pos.mpr ⟨t,ht⟩
  have th : (P ∩ old z).card = 3 := by omega
  have one : (P \ old z).card = 1 := by omega
  obtain ⟨x,hx⟩ := card_pos.mp (show 0 < (P ∩ old z).card by omega)
  obtain ⟨xp,xo⟩ := mem_inter.mp hx
  have eq (p : Edge) (hp : p ∈ z.F) : (P ∩ p).card = 1 := by
    symm
    exact (sum_eq_sum_iff_of_le low).mp (by rw [sum_const,smul_eq_mul,h.nine,b,th]) p hp
  have covered (q : Edge) (hq : q ∈ z.G) : x ∈ q ∨ t ∈ q := by
    obtain ⟨y,hy⟩ := hits q (mem_filter.mp hq).1
    obtain ⟨yp,yq⟩ := mem_inter.mp hy
    by_cases yo : y ∈ old z
    · left
      by_contra xq
      obtain ⟨p,ph,px⟩ := h.parallel q hq y yo yq x xo xq
      obtain ⟨pf,py⟩ := mem_filter.mp ph
      have yx := card_le_one.mp (eq p pf).le y (mem_inter.mpr ⟨yp,py⟩) x (mem_inter.mpr ⟨xp,px⟩)
      exact xq (yx ▸ yq)
    · right
      have yt := card_le_one.mp one.le y (mem_sdiff.mpr ⟨yp,yo⟩) t ht
      exact yt ▸ yq
  have gap : (∑ q ∈ z.G, z.w q) ≤ load z.G z.w x + load z.G z.w t := by
    simp only [load,star,sum_filter,← sum_add_distrib]
    apply sum_le_sum
    intro q hq
    have w := z.hw q (mem_filter.mp hq).1
    rcases covered q hq with u | u <;> simp [u] <;> split <;> linarith
  rw [h.total,h.high_load,h.high_load,ite_eq_left xo,ite_eq_right (mem_sdiff.mp ht).2] at gap
  norm_num at gap

theorem compatible_four (P : Edge) (size : P.card = 4) (hits : ∀ q ∈ z.s, (P ∩ q).Nonempty) :
    P ∈ z.F := by
  have sub := h.all_old P size hits
  have one (q : Edge) (hq : q ∈ z.G) : (P ∩ q).card = 1 := by
    have low (r : Edge) (hr : r ∈ z.G) : z.w r ≤ ((P ∩ r).card : ℝ) * z.w r := by
      apply le_mul_of_one_le_left (z.hw r (mem_filter.mp hr).1)
      exact_mod_cast (show 1 ≤ (P ∩ r).card from card_pos.mpr (hits r (mem_filter.mp hr).1))
    have a := (sum_eq_sum_iff_of_le low).mp (by
      rw [h.total,load_sum]
      have row (x : Site) (hx : x ∈ P) : load z.G z.w x = 9 := by rw [h.high_load,ite_eq_left (sub hx)]
      rw [sum_congr rfl row,sum_const,nsmul_eq_mul,size]
      norm_num) q hq
    have b : ((P ∩ q).card : ℝ) = 1 := by
      apply mul_right_cancel₀ (h.positive q (mem_filter.mp hq).1).ne'
      rw [one_mul,← a]
    exact_mod_cast b
  have pair (x : Site) (hx : x ∈ P) (y : Site) (hy : y ∈ P) (ne : y ≠ x) :
      1 ≤ deg (star z.F x) y := by
    have hi := h.high_load x
    rw [ite_eq_left (sub hx)] at hi
    obtain ⟨q,hq⟩ := (star z.G x).nonempty_of_sum_ne_zero (f := z.w)
      (by change load z.G z.w x ≠ 0; linarith)
    obtain ⟨g,xq⟩ := mem_filter.mp hq
    have yq : y ∉ q := fun he => ne (card_le_one.mp (one q g).le y (mem_inter.mpr ⟨hy,he⟩)
      x (mem_inter.mpr ⟨hx,xq⟩))
    obtain ⟨p,hp,yp⟩ := h.parallel q g x (sub hx) xq y (sub hy) yq
    exact card_pos.mpr ⟨p,mem_filter.mpr ⟨hp,yp⟩⟩
  have lower (x : Site) (hx : x ∈ P) : 6 ≤ ∑ p ∈ star z.F x, (P ∩ p).card := by
    rw [incidences_one,← add_sum_erase P _ hx]
    have self : deg (star z.F x) x = 3 := by
      have s : star (star z.F x) x = star z.F x := by ext; simp [star]
      unfold deg
      rw [s]
      exact h.three x (sub hx)
    have u := sum_le_sum (s := P.erase x) (fun y hy => pair x hx y (mem_erase.mp hy).2 (mem_erase.mp hy).1)
    rw [sum_const,smul_eq_mul,card_erase_of_mem hx,size] at u
    omega
  have sq := sum_le_sum lower
  rw [sum_const,smul_eq_mul,size,← incidences] at sq
  by_contra absent
  have upper (p : Edge) (hp : p ∈ z.F) :
      (P ∩ p).card * (P ∩ p).card + 3 ≤ 4 * (P ∩ p).card := by
    have a := card_pos.mpr (hits p (mem_filter.mp hp).1)
    have b : (P ∩ p).card < 4 := by
      by_contra! hh
      have l : P ∩ p = P := eq_of_subset_of_card_le inter_subset_left (by omega)
      have r : P ∩ p = p := eq_of_subset_of_card_le inter_subset_right
        (by rw [show p.card = 4 from (mem_filter.mp hp).2]; exact hh)
      exact absent ((l.symm.trans r).symm ▸ hp)
    generalize (P ∩ p).card = m at *
    interval_cases m <;> decide
  have high := sum_le_sum upper
  rw [sum_add_distrib,sum_const,smul_eq_mul,h.nine,← mul_sum,h.nine_hits,inter_eq_left.mpr sub,size] at high
  omega

theorem transfer {w : Model} (s : z.s ⊆ w.s) : w.F = z.F := by
  ext p
  constructor
  · intro hp
    obtain ⟨ps,sz⟩ := mem_filter.mp hp
    exact h.compatible_four p sz fun q hq => w.hi p ps q (s hq)
  · intro hp
    obtain ⟨ps,sz⟩ := mem_filter.mp hp
    exact mem_filter.mpr ⟨s ps,sz⟩

#print axioms transfer
end Stars15.Inverse.Frame
