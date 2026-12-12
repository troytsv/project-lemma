import PhysicalDeletion
import Mathlib.Algebra.Field.ZMod

namespace SixthCross

open Finset

def laws {p : ℕ} (B : Finset (ZMod p)) : Finset (ZMod p × ZMod p) :=
  (((Modular019.reflections B ×ˢ {0}) ∪ ((B.image (fun b => 2*b)) ×ˢ {-1})) ∪
    ((B.image (fun b => -b)) ×ˢ {2})) ∪ {(0,1)}

def ev {p : ℕ} (f : ZMod p × ZMod p) (z : ZMod p) : ZMod p := f.1 + f.2*z

private theorem laws_image_subset {p : ℕ} (B : Finset (ZMod p)) (z : ZMod p) :
    (laws B).image (fun f => ev f z) ⊆ Modular019.reflections (insert z B) := by
  intro v hv
  obtain ⟨⟨c,k⟩,hLaw,rfl⟩ := mem_image.mp hv
  simp only [laws, mem_union, mem_product, mem_singleton] at hLaw
  rcases hLaw with (((h₀ | h₁) | h₂) | h₃)
  · obtain ⟨hc,rfl⟩ := h₀
    obtain ⟨a,ha,b,hb,he⟩ := Modular019.mem_reflections.mp hc
    exact Modular019.mem_reflections.mpr
      ⟨a,mem_insert.mpr (Or.inr ha),b,mem_insert.mpr (Or.inr hb),by simpa [ev] using he⟩
  · obtain ⟨hc,rfl⟩ := h₁
    obtain ⟨b,hb,rfl⟩ := mem_image.mp hc
    exact Modular019.mem_reflections.mpr
      ⟨b,mem_insert.mpr (Or.inr hb),z,mem_insert_self _ _,by simp [ev,sub_eq_add_neg]⟩
  · obtain ⟨hc,rfl⟩ := h₂
    obtain ⟨b,hb,rfl⟩ := mem_image.mp hc
    exact Modular019.mem_reflections.mpr
      ⟨z,mem_insert_self _ _,b,mem_insert.mpr (Or.inr hb),by simp [ev,sub_eq_add_neg,add_comm]⟩
  · exact Modular019.mem_reflections.mpr
      ⟨z,mem_insert_self _ _,z,mem_insert_self _ _,by rw [h₃]; simp [ev,two_mul]⟩

theorem ev_eq_iff_div {p : ℕ} [Fact p.Prime] {f g : ZMod p × ZMod p} {z : ZMod p}
    (h : f.2 ≠ g.2) : ev f z = ev g z ↔ z = (g.1-f.1)/(f.2-g.2) := by
  rw [eq_div_iff (sub_ne_zero.mpr h)]
  unfold ev
  constructor <;> intro he <;> linear_combination he

theorem cross_of_small {p : ℕ} [Fact p.Prime] {B : Finset (ZMod p)} {z : ZMod p}
    (hs : (Modular019.reflections (insert z B)).card ≤ 26) (hl : 26 < (laws B).card) :
    ∃ f ∈ laws B, ∃ g ∈ laws B, f.2 ≠ g.2 ∧ z = (g.1-f.1)/(f.2-g.2) := by
  have hsize := (card_le_card (laws_image_subset B z)).trans hs
  obtain ⟨f,hf,g,hg,hfg,he⟩ := exists_ne_map_eq_of_card_image_lt (hsize.trans_lt hl)
  have hslopes : f.2 ≠ g.2 := by
    intro hslopes
    have hconst : f.1 = g.1 := by
      change f.1 + f.2*z = g.1 + g.2*z at he
      rw [hslopes] at he
      exact add_right_cancel he
    exact hfg (Prod.ext hconst hslopes)
  exact ⟨f,hf,g,hg,hslopes,(ev_eq_iff_div hslopes).mp he⟩

#print axioms ev_eq_iff_div
#print axioms cross_of_small

end SixthCross
