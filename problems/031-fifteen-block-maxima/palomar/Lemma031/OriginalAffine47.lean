module

public import Lemma031.OriginalTriple47

@[expose] public section

open Finset
namespace Stars15.Envelope.Rows

variable {F : Family} (h : Rows F) (cap : ∀ x : Site, deg F x ≤ 3)
include h cap

/-- Four degrees on one row add up to twelve, so each attains the cap. -/
theorem three {x : Site} (hx : x ∈ active F) : deg F x = 3 := by
  obtain ⟨p,hp⟩ := card_pos.mp (mem_filter.mp hx).2
  obtain ⟨pf,xp⟩ := mem_filter.mp hp
  have le (y : Site) (_ : y ∈ p) : deg F y ≤ 3 := cap y
  exact (sum_eq_sum_iff_of_le le).mp (by
    rw [h.row_sum p pf,sum_const,smul_eq_mul,h.four p pf]) x xp

theorem twelve : (active F).card = 12 := by
  have eq := Inverse.incidences_one F (active F)
  have size (p : Edge) (hp : p ∈ F) : (active F ∩ p).card = 4 := by
    have sub : p ⊆ active F := fun x hx =>
      mem_filter.mpr ⟨mem_univ _,card_pos.mpr ⟨p,mem_filter.mpr ⟨hp,hx⟩⟩⟩
    rw [inter_eq_right.mpr sub,h.four p hp]
  rw [sum_congr rfl size,sum_const,smul_eq_mul,h.nine,
      sum_congr rfl (fun _ hx => h.three cap hx),sum_const,smul_eq_mul] at eq
  omega

/-- Every hitting triple consists entirely of active sites of degree three
and meets each of the nine rows exactly once. -/
theorem triple_exact {B : Edge} (b : B.card = 3)
    (hit : ∀ p ∈ F, (B ∩ p).Nonempty) :
    (∀ x ∈ B, deg F x = 3) ∧ ∀ p ∈ F, (B ∩ p).card = 1 := by
  have lo (p : Edge) (hp : p ∈ F) : 1 ≤ (B ∩ p).card := card_pos.mpr (hit p hp)
  have hi (x : Site) (_ : x ∈ B) : deg F x ≤ 3 := cap x
  have l := sum_le_sum lo
  have u := sum_le_sum hi
  rw [sum_const,smul_eq_mul,h.nine,Inverse.incidences_one] at l
  rw [sum_const,smul_eq_mul,b] at u
  constructor
  · exact (sum_eq_sum_iff_of_le hi).mp (by rw [sum_const,smul_eq_mul,b]; omega)
  · intro p hp
    symm
    exact (sum_eq_sum_iff_of_le lo).mp (by
      rw [sum_const,smul_eq_mul,h.nine,Inverse.incidences_one]; omega) p hp

/-- A site in the difference meets each site of the second triple on
some row. A common site would give two hits there by the first triple. -/
theorem parallel {B C : Edge}
    (b : B.card = 3) (hb : ∀ p ∈ F, (B ∩ p).Nonempty)
    (c : C.card = 3) (hc : ∀ p ∈ F, (C ∩ p).Nonempty) :
    B = C ∨ Disjoint B C := by
  by_cases eq : B = C
  · exact Or.inl eq
  have bad : ¬ B ⊆ C := fun sub => eq (eq_of_subset_of_card_le sub (by omega))
  obtain ⟨x,hx⟩ := sdiff_nonempty.mpr bad
  obtain ⟨xb,xc⟩ := mem_sdiff.mp hx
  obtain ⟨db,one⟩ := h.triple_exact cap b hb
  right
  apply disjoint_left.mpr
  intro y yb yc
  have xy := (h.outside hc xc).2 ((db x xb).trans c.symm) y yc
  obtain ⟨p,hp⟩ := card_pos.mp (show 0 < freq F x y by rw [xy]; decide)
  obtain ⟨px,yp⟩ := mem_filter.mp hp
  obtain ⟨pf,xp⟩ := mem_filter.mp px
  have same := card_le_one.mp (one p pf).le x (mem_inter.mpr ⟨xb,xp⟩)
    y (mem_inter.mpr ⟨yb,yp⟩)
  exact xc (same.symm ▸ yc)

end Stars15.Envelope.Rows
