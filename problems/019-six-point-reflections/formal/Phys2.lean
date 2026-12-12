import ChartSolve
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Prod

namespace Phys2

open Finset ChartSolve

def pts : Finset W := {(0,0,0), (1,0,0), (0,1,0), (2,1,0), (0,0,1)}

def refl (a b : W) : W :=
  (2*a.1-b.1, 2*a.2.1-b.2.1, 2*a.2.2-b.2.2)

def forms : Finset W := (pts ×ˢ pts).image (fun q => refl q.1 q.2)

def sub (a b : W) : W := (a.1-b.1, a.2.1-b.2.1, a.2.2-b.2.2)

def distinctPairs : Finset (W × W) := (pts ×ˢ pts).filter (fun q => q.1 ≠ q.2)

def forbidden : Finset W := distinctPairs.image (fun q => sub q.1 q.2) ∪
  (distinctPairs ×ˢ pts).image (fun q => sub (refl q.1.1 q.1.2) q.2)

def physical {p : ℕ} (x y : ZMod p) : Finset (ZMod p) := {0,1,x,x+2,y}

def reflections {p : ℕ} (A : Finset (ZMod p)) : Finset (ZMod p) :=
  (A ×ˢ A).image (fun q => 2*q.1-q.2)

def APFree {p : ℕ} (A : Finset (ZMod p)) : Prop :=
  ∀ a ∈ A, ∀ b ∈ A, ∀ c ∈ A, a+c = 2*b → a = b

theorem pts_card : pts.card = 5 := by decide

@[simp] theorem ev_sub {p : ℕ} (a b : W) (x y : ZMod p) :
    ev (sub a b) x y = ev a x y - ev b x y := by
  simp [ev, sub]
  ring

@[simp] theorem ev_refl {p : ℕ} (a b : W) (x y : ZMod p) :
    ev (refl a b) x y = 2*ev a x y - ev b x y := by
  simp [ev, refl]
  ring

theorem pts_image {p : ℕ} (x y : ZMod p) :
    pts.image (fun f => ev f x y) = physical x y := by
  simp [pts, ev, physical, image_insert, add_comm]

theorem forms_image {p : ℕ} (x y : ZMod p) :
    forms.image (fun f => ev f x y) = reflections (physical x y) := by
  rw [← pts_image x y]
  ext z
  simp only [forms, reflections, image_image, mem_image, mem_product,
    Function.comp_apply, ev_refl]
  constructor
  · rintro ⟨⟨a,b⟩,⟨ha,hb⟩,rfl⟩
    exact ⟨⟨ev a x y, ev b x y⟩, ⟨⟨a,ha,rfl⟩,⟨b,hb,rfl⟩⟩, rfl⟩
  · rintro ⟨⟨_,_⟩,⟨⟨a,ha,rfl⟩,⟨b,hb,rfl⟩⟩,rfl⟩
    exact ⟨⟨a,b⟩,⟨ha,hb⟩,rfl⟩

theorem eval_injective_on_pts {p : ℕ} {x y : ZMod p} (hc : (physical x y).card = 5) :
    Set.InjOn (fun f => ev f x y) (pts : Set W) := by
  apply Finset.card_image_iff.mp
  rwa [pts_image, pts_card]

theorem forbidden_ne_zero {p : ℕ} {x y : ZMod p} (hc : (physical x y).card = 5)
    (hf : APFree (physical x y)) {r : W} (hr : r ∈ forbidden) : ev r x y ≠ 0 := by
  have hinj := eval_injective_on_pts hc
  have him (a : W) (ha : a ∈ pts) : ev a x y ∈ physical x y := by
    rw [← pts_image]
    exact mem_image_of_mem _ ha
  intro hzero
  rcases mem_union.mp hr with hp | hq
  · obtain ⟨⟨a,b⟩,hmem,rfl⟩ := mem_image.mp hp
    obtain ⟨hab, hne⟩ := mem_filter.mp hmem
    obtain ⟨ha,hb⟩ := mem_product.mp hab
    exact hne (hinj ha hb (sub_eq_zero.mp (by simpa only [ev_sub] using hzero)))
  · obtain ⟨⟨⟨a,b⟩,c⟩,hmem,rfl⟩ := mem_image.mp hq
    obtain ⟨hab,hc'⟩ := mem_product.mp hmem
    obtain ⟨hab',hne⟩ := mem_filter.mp hab
    obtain ⟨ha,hb⟩ := mem_product.mp hab'
    have heq : ev b x y + ev c x y = 2 * ev a x y := by
      simp only [ev_sub, ev_refl] at hzero
      linear_combination -hzero
    exact hne (hinj hb ha (hf _ (him b hb) _ (him a ha) _ (him c hc') heq)).symm

end Phys2
