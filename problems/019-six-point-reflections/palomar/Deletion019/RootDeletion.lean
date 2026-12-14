module

public import Deletion019.AffineE

@[expose] public section

namespace Score27Pilot.E
open Finset Modular019

variable {K : Type} [Field K] [DecidableEq K]

theorem pullback (p : ℕ) [CharP K p] (hp : p=0 ∨ p.Prime ∧ 29 ≤ p)
    {A : Finset K} (hc : A.card = 6) (hf : ProgressionFree A) (hs : (reflections A).card ≤ 27)
    {xs : List ℕ} (hx : xs ∈ candidates) {t d : K} (hd : d ≠ 0)
    (he : points K xs = A.image (fun w => t+d*w)) :
    ∃ z ∈ A, (reflections (A.erase z)).card ≤ 21 := by
  let f := fun w : K => t+d*w
  have inj : Function.Injective f := by
    intro a b h
    exact mul_left_cancel₀ hd (add_left_cancel h)
  have comm (x y : K) : 2*f x-f y=f (2*x-y) := by dsimp [f]; ring
  have ct (B : Finset K) : (reflections (B.image f)).card = (reflections B).card := by
    have key : reflections (B.image f) = (reflections B).image f := by
      ext z
      rw [mem_reflections,mem_image]
      constructor
      · rintro ⟨x,hx',y,hy',rfl⟩
        obtain ⟨a,ha,rfl⟩ := mem_image.mp hx'
        obtain ⟨b,hb,rfl⟩ := mem_image.mp hy'
        exact ⟨_,mem_reflections.mpr ⟨a,ha,b,hb,rfl⟩,(comm a b).symm⟩
      · rintro ⟨v,hv,rfl⟩
        obtain ⟨a,ha,b,hb,rfl⟩ := mem_reflections.mp hv
        exact ⟨_,mem_image_of_mem _ ha,_,mem_image_of_mem _ hb,comm a b⟩
    rw [key,card_image_of_injective _ inj]
  have hi : ProgressionFree (A.image f) := by
    intro x hx' y hy' z hz h
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hx'
    obtain ⟨b,hb,rfl⟩ := mem_image.mp hy'
    obtain ⟨c,hc',rfl⟩ := mem_image.mp hz
    have ha' : a=2*b-c := by
      apply inj
      rw [← comm]
      linear_combination h
    exact congrArg f (hf _ ha _ hb _ hc' (by rw [ha']; ring))
  have h0 := worst_excludes K p hp xs hx
  change points K xs = A.image f at he
  rw [he,card_image_of_injective _ inj,ct] at h0
  obtain ⟨z,hz,hdel⟩ := h0 hc hi hs
  obtain ⟨a,ha,rfl⟩ := mem_image.mp hz
  rw [← image_erase inj,ct] at hdel
  exact ⟨a,ha,hdel⟩

theorem root_deletion (p : ℕ) [CharP K p] (hp : p=0 ∨ p.Prime ∧ 29 ≤ p)
    (x y : K) {r s : W} (hr : r ∈ first) (hs : s ∈ second)
    (er : evalK K r x y = 0) (es : evalK K s x y = 0)
    (A : Finset K) (ha : A={0,1,-4,x,x+2,y}) (hc : A.card = 6)
    (hf : ProgressionFree A) (h : (reflections A).card ≤ 27) :
    ∃ z ∈ A, (reflections (A.erase z)).card ≤ 21 := by
  subst A
  obtain ⟨_,hx,_,_,hd,he⟩ := affine K p (hp.imp_right And.right) x y hr hs er es
  exact pullback p hp hc hf h hx hd he

#print axioms root_deletion
end Score27Pilot.E
