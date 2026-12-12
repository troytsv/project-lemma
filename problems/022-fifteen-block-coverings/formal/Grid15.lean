import Compatible15

open Finset
namespace Stars15.Inverse

def rows (z : Model) : Family := z.G.image (fun q => q ∩ old z)
def newSites (z : Model) := univ \ old z
def missed (z : Model) (q : Edge) := newSites z \ q

namespace Frame
variable {z : Model} (h : Frame z)
include h

theorem row_size (r : Edge) (hr : r ∈ rows z) : r.card = 3 := by
  obtain ⟨q,hq,rfl⟩ := mem_image.mp hr
  exact h.three_old q hq

theorem outside_size : (newSites z).card = 3 := by
  rw [newSites,card_sdiff_of_subset (subset_univ _),card_univ,Fintype.card_fin,h.twelve]

theorem omit_one (q : Edge) (hq : q ∈ z.G) : (missed z q).card = 1 := by
  have partition : q ∩ newSites z = q \ old z := by ext; simp [newSites]
  have a := card_sdiff_add_card_inter q (old z)
  have b := card_sdiff_add_card_inter (newSites z) q
  rw [h.high q hq,h.three_old q hq] at a
  rw [inter_comm,partition,h.outside_size] at b
  unfold missed
  omega

theorem row_id (q : Edge) (g : q ∈ z.G) (r : Edge) (hr : r ∈ rows z) (x : Site)
    (hx : x ∈ r) : x ∈ q ↔ q ∩ old z = r := by
  obtain ⟨e,ge,rfl⟩ := mem_image.mp hr
  obtain ⟨xe,xo⟩ := mem_inter.mp hx
  constructor
  · intro xq
    symm
    apply eq_of_subset_of_card_le _ (by rw [h.three_old q g,h.three_old e ge])
    intro y hy
    obtain ⟨ye,yo⟩ := mem_inter.mp hy
    apply mem_inter.mpr
    refine ⟨?_,yo⟩
    by_contra yq
    obtain ⟨p,hp,py⟩ := h.parallel q g x xo xq y yo yq
    obtain ⟨pf,xp⟩ := mem_filter.mp hp
    have a : p.card = 4 := (mem_filter.mp pf).2
    have b := h.high e ge
    have one := h.linear p pf e (mem_filter.mp ge).1 (by grind)
    exact yq ((card_le_one.mp one.le x (mem_inter.mpr ⟨xp,xe⟩) y (mem_inter.mpr ⟨py,ye⟩)) ▸ xq)
  · intro eq
    rw [← eq] at hx
    exact (mem_inter.mp hx).1

theorem row_sum (r : Edge) (hr : r ∈ rows z) :
    ∑ q ∈ z.G with q ∩ old z = r, z.w q = 9 := by
  obtain ⟨x,hx⟩ := card_pos.mp (show 0 < r.card by rw [h.row_size r hr]; decide)
  have s : z.G.filter (fun q => q ∩ old z = r) = star z.G x := by
    ext q
    simp only [star,mem_filter]
    exact and_congr_right fun hq => (h.row_id q hq r hr x hx).symm
  have xo : x ∈ old z := by
    obtain ⟨q,_,rfl⟩ := mem_image.mp hr
    exact (mem_inter.mp hx).2
  rw [s]
  exact (h.high_load x).trans (ite_eq_left xo)

theorem four_rows : (rows z).card = 4 := by
  have same : (∑ r ∈ rows z, ∑ q ∈ z.G with q ∩ old z = r, z.w q) = ∑ q ∈ z.G, z.w q := by
    simp only [sum_filter]
    rw [sum_comm]
    apply sum_congr rfl
    intro q hq
    have u : q ∩ old z ∈ rows z := mem_image_of_mem _ hq
    simp [u]
  rw [sum_congr rfl h.row_sum,sum_const,nsmul_eq_mul,h.total] at same
  have count : ((rows z).card : ℝ) = 4 := by linarith
  exact_mod_cast count

theorem col_sum (x : Site) (hx : x ∈ newSites z) :
    ∑ q ∈ z.G with x ∉ q, z.w q = 12 := by
  have split := sum_filter_add_sum_filter_not z.G (fun p => x ∈ p) z.w
  have hi := h.high_load x
  rw [ite_eq_right (mem_sdiff.mp hx).2] at hi
  unfold load star at hi
  rw [hi,h.total] at split
  linarith

theorem grid (q : Edge) (g : q ∈ z.G) :
    ∃ r ∈ rows z, ∃ x ∈ newSites z, q = r ∪ (newSites z).erase x := by
  obtain ⟨x,hx⟩ := card_eq_one.mp (h.omit_one q g)
  have xm : x ∈ missed z q := by rw [hx]; simp
  refine ⟨q ∩ old z,mem_image_of_mem _ g,x,(mem_sdiff.mp xm).1,?_⟩
  ext i
  have hiff : (i ∉ old z ∧ i ∉ q) ↔ i = x := by
    simpa [missed,newSites] using (show i ∈ missed z q ↔ i = x by rw [hx]; simp)
  simp only [newSites,mem_union,mem_inter,mem_erase,mem_sdiff,mem_univ,true_and,ne_eq]
  tauto

#print axioms four_rows
#print axioms grid
end Frame
end Stars15.Inverse
