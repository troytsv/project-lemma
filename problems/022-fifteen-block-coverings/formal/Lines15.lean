import Frame15

open Finset
namespace Stars15.Inverse

theorem incidences (A : Family) (P : Edge) (w : Edge → ℕ) :
    (∑ p ∈ A, (P ∩ p).card * w p) = ∑ x ∈ P, ∑ p ∈ star A x, w p := by
  simp only [star,sum_filter]
  rw [sum_comm (s := P)]
  apply sum_congr rfl
  intro p _
  rw [← sum_filter,filter_mem_eq_inter,sum_const,smul_eq_mul]

theorem incidences_one (A : Family) (P : Edge) :
    (∑ p ∈ A, (P ∩ p).card) = ∑ x ∈ P, deg A x := by
  simpa [deg] using incidences A P (fun _ => 1)

theorem load_sum (A : Family) (P : Edge) (w : Edge → ℝ) :
    (∑ p ∈ A, ((P ∩ p).card : ℝ) * w p) = ∑ x ∈ P, load A w x := by
  simp only [load,star,sum_filter]
  rw [sum_comm (s := P)]
  apply sum_congr rfl
  intro p _
  rw [← sum_filter,filter_mem_eq_inter,sum_const,nsmul_eq_mul]

variable {z : Model}

theorem inside {p : Edge} (hp : p ∈ z.F) : p ⊆ old z := by
  intro x hx
  exact mem_filter.mpr ⟨mem_univ _,card_pos.mpr ⟨p,mem_filter.mpr ⟨hp,hx⟩⟩⟩

namespace Frame
variable (h : Frame z)
include h

theorem high_load (x : Site) :
    load z.G z.w x = if x ∈ old z then 9 else 24 := by
  have e : load z.F z.w x = (deg z.F x : ℝ) * 5 := by
    unfold load deg
    rw [sum_congr (show star z.F x = star z.F x from rfl) (fun p hp => h.five p (mem_filter.mp hp).1),sum_const,nsmul_eq_mul]
  have l := z.parts x
  rw [h.tight x,e] at l
  split
  · next hx => rw [h.three x hx] at l; norm_num at l; linarith
  · next hx =>
      have zero : deg z.F x = 0 := by simpa [old] using hx
      rw [zero] at l
      simpa using l

theorem nine_hits (P : Edge) :
    (∑ p ∈ z.F, (P ∩ p).card) = (P ∩ old z).card * 3 := by
  rw [incidences_one]
  have eq (x : Site) (_hx : x ∈ P) : deg z.F x = if x ∈ old z then 3 else 0 := by
    split
    · exact h.three _ (by assumption)
    · next hx => simpa [old] using hx
  rw [sum_congr rfl eq,← sum_filter,filter_mem_eq_inter,sum_const,smul_eq_mul]

theorem three_old (q : Edge) (hq : q ∈ z.G) : (q ∩ old z).card = 3 := by
  have e := h.nine_hits q
  have one (p : Edge) (hp : p ∈ z.F) : (q ∩ p).card = 1 := by
    have a : p.card = 4 := (mem_filter.mp hp).2
    have b := h.high q hq
    rw [inter_comm]
    exact h.linear p hp q (mem_filter.mp hq).1 (by grind)
  rw [sum_congr rfl one,sum_const,smul_eq_mul,h.nine] at e
  omega

theorem parallel (q : Edge) (hq : q ∈ z.G) (x : Site) (hx : x ∈ old z)
    (xq : x ∈ q) (y : Site) (hy : y ∈ old z) (yq : y ∉ q) :
    ∃ p ∈ star z.F x, y ∈ p := by
  let U := (star z.F x).biUnion (fun p => p.erase x)
  have info (p : Edge) (hp : p ∈ star z.F x) : p ∈ z.F ∧ x ∈ p := mem_filter.mp hp
  have unique (p : Edge) (hp : p ∈ star z.F x) (r : Edge) (hr : r ∈ z.s)
      (xr : x ∈ r) (ne : p ≠ r) :
      Disjoint (p.erase x) r := by
    have one := h.linear p (info p hp).1 r hr ne
    intro t ht ht' i hi
    obtain ⟨ix,ip⟩ := mem_erase.mp (ht hi)
    exact (ix (card_le_one.mp one.le i (mem_inter.mpr ⟨ip,ht' hi⟩)
      x (mem_inter.mpr ⟨(info p hp).2,xr⟩))).elim
  have dis : Set.PairwiseDisjoint (↑(star z.F x) : Set Edge) (fun p => p.erase x) := by
    intro p hp r hr ne
    exact (unique p hp r (mem_filter.mp (info r hr).1).1 (info r hr).2 ne).mono_right
      (erase_subset _ _)
  have sub : U ⊆ old z \ q := by
    intro i hi
    obtain ⟨p,hp,ip⟩ := mem_biUnion.mp hi
    have a : p.card = 4 := (mem_filter.mp (info p hp).1).2
    have b := h.high q hq
    exact mem_sdiff.mpr ⟨inside (info p hp).1 (mem_erase.mp ip).2,
      disjoint_left.mp (unique p hp q (mem_filter.mp hq).1 xq (by grind)) ip⟩
  have count (p : Edge) (hp : p ∈ star z.F x) : (p.erase x).card = 3 := by
    rw [card_erase_of_mem (info p hp).2,show p.card = 4 from (mem_filter.mp (info p hp).1).2]
  have eq : U = old z \ q := by
    apply eq_of_subset_of_card_le sub
    have d : (star z.F x).card = 3 := h.three x hx
    have k := card_sdiff_add_card_inter (old z) q
    rw [inter_comm,h.three_old q hq,h.twelve] at k
    unfold U
    rw [card_biUnion dis,sum_congr rfl count,sum_const,smul_eq_mul,d]
    omega
  have uy : y ∈ U := eq.symm ▸ mem_sdiff.mpr ⟨hy,yq⟩
  obtain ⟨p,hp,py⟩ := mem_biUnion.mp uy
  exact ⟨p,hp,(mem_erase.mp py).2⟩

end Frame
end Stars15.Inverse
