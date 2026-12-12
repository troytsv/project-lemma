import Physical
import Chart1
import Chart2

open Finset

namespace SplitFive

private theorem complete_one {α : Type*} [DecidableEq α] {C S : Finset α}
    (h : S ⊆ C) (hc : (C \ S).card = 1) : ∃ x, C = insert x S := by
  obtain ⟨x, he⟩ := card_eq_one.mp hc
  have hu := sdiff_union_of_subset h
  rw [he] at hu
  refine ⟨x, ?_⟩
  ext w
  have hw := congrArg (fun A : Finset α => w ∈ A) hu
  simp only [mem_insert, mem_union, mem_singleton] at hw ⊢
  tauto

private theorem complete_two {α : Type*} [DecidableEq α] {C S : Finset α}
    (h : S ⊆ C) (hc : (C \ S).card = 2) : ∃ x y, C = insert x (insert y S) := by
  obtain ⟨x, y, _, he⟩ := card_eq_two.mp hc
  have hu := sdiff_union_of_subset h
  rw [he] at hu
  refine ⟨x, y, ?_⟩
  ext w
  have hw := congrArg (fun A : Finset α => w ∈ A) hu
  simp only [mem_insert, mem_union, mem_singleton] at hw ⊢
  tauto

section Prime

variable {p : ℕ} [Fact p.Prime]

private theorem cast_ne {a b : ℕ} (ha : a < p) (hb : b < p) (hne : a ≠ b) :
    (a : ZMod p) ≠ (b : ZMod p) :=
  fun he => hne (Prime019.cast_inj_of_lt ha hb he)

private theorem shape_refl (A : Finset (ZMod p)) : Prime019.HasAffineShape A A := by
  refine ⟨0, 1, one_ne_zero, ?_⟩
  have he : Prime019.affine (0 : ZMod p) 1 = id := by
    funext w
    simp [Prime019.affine]
  rw [he, image_id]

private theorem chart_one (hp : 27 < p) {C : Finset (ZMod p)}
    (hc : C.card = 5) (h0 : 0 ∈ C) (h1 : 1 ∈ C) (h3 : 3 ∈ C) :
    ∃ x y : ZMod p, ChartPhys.physical x y = C := by
  let S : Finset (ZMod p) := {0, 1, 3}
  have hs : S ⊆ C := by
    intro w hw
    simp only [S, mem_insert, mem_singleton] at hw
    rcases hw with rfl | rfl | rfl <;> assumption
  have h03 : (0 : ZMod p) ≠ 3 := by
    simpa using cast_ne (p := p) (a := 0) (b := 3) (by omega) (by omega) (by decide)
  have h13 : (1 : ZMod p) ≠ 3 := by
    simpa using cast_ne (p := p) (a := 1) (b := 3) (by omega) (by omega) (by decide)
  have hs_card : S.card = 3 := by simp [S, h03, h13]
  obtain ⟨x,y,he⟩ := complete_two hs (by rw [card_sdiff_of_subset hs, hc, hs_card])
  refine ⟨x, y, ?_⟩
  ext w
  simp only [ChartPhys.physical, he, S, mem_insert, mem_singleton]
  tauto

/-- Five points containing the specified anchors lie in one of the two charts up to affine shape. -/
theorem cases_of_anchors (hp : 27 < p) {C : Finset (ZMod p)} {z : ZMod p}
    (hc : C.card = 5) (h0 : 0 ∈ C) (h1 : 1 ∈ C) (hz : z ∈ C) (hz2 : z+2 ∈ C)
    (hz0 : z ≠ 0) (hz21 : z+2 ≠ 1) :
    ∃ x y : ZMod p, Prime019.HasAffineShape (ChartPhys.physical x y) C ∨
      Prime019.HasAffineShape (Phys2.physical x y) C := by
  by_cases hz1 : z = 1
  · have h3 : (3 : ZMod p) ∈ C := by
      rwa [hz1, show (1 : ZMod p) + 2 = 3 by ring] at hz2
    obtain ⟨x,y,he⟩ := chart_one hp hc h0 h1 h3
    exact ⟨x, y, Or.inl (he ▸ shape_refl C)⟩
  by_cases hz20 : z+2 = 0
  · let D := C.image (Prime019.affine 1 (-1))
    have hn : (-1 : ZMod p) ≠ 0 := neg_ne_zero.mpr one_ne_zero
    have hDc : D.card = 5 := by
      exact (card_image_of_injective _ (Prime019.affine_inj 1 hn)).trans hc
    have hD0 : 0 ∈ D := mem_image.mpr ⟨1, h1, by simp [Prime019.affine]⟩
    have hD1 : 1 ∈ D := mem_image.mpr ⟨0, h0, by simp [Prime019.affine]⟩
    have hD3 : (3 : ZMod p) ∈ D := by
      refine mem_image.mpr ⟨z, hz, ?_⟩
      unfold Prime019.affine
      linear_combination -hz20
    obtain ⟨x,y,he⟩ := chart_one hp hDc hD0 hD1 hD3
    exact ⟨x, y, Or.inl ⟨1, -1, hn, he⟩⟩
  let S : Finset (ZMod p) := {0,1,z,z+2}
  have hs : S ⊆ C := by
    intro w hw
    simp only [S, mem_insert, mem_singleton] at hw
    rcases hw with rfl | rfl | rfl | rfl <;> assumption
  have h20 : (2 : ZMod p) ≠ 0 := by
    simpa using cast_ne (p := p) (a := 2) (b := 0) (by omega) (by omega) (by decide)
  have hzz : z ≠ z+2 := by
    intro he
    exact h20 (add_left_cancel (show z+2 = z+0 by simpa using he.symm))
  have h0s : (0 : ZMod p) ∉ ({1,z,z+2} : Finset _) := by
    simp only [mem_insert, mem_singleton, not_or]
    exact ⟨zero_ne_one, hz0.symm, fun he => hz20 he.symm⟩
  have h1s : (1 : ZMod p) ∉ ({z,z+2} : Finset _) := by
    simp only [mem_insert, mem_singleton, not_or]
    exact ⟨fun he => hz1 he.symm, hz21.symm⟩
  have hzs : z ∉ ({z+2} : Finset _) := fun he => hzz (mem_singleton.mp he)
  have hs_card : S.card = 4 := by
    unfold S
    rw [card_insert_of_notMem h0s, card_insert_of_notMem h1s, card_insert_of_notMem hzs, card_singleton]
  obtain ⟨y,hy⟩ := complete_one hs (by rw [card_sdiff_of_subset hs, hc, hs_card])
  have he : Phys2.physical z y = C := by
    ext w
    simp only [Phys2.physical, hy, S, mem_insert, mem_singleton]
    tauto
  exact ⟨z, y, Or.inr (he ▸ shape_refl C)⟩

end Prime

#print axioms SplitFive.cases_of_anchors

end SplitFive
