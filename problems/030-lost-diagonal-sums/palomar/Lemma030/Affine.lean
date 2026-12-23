module

public import Lemma030.PrimeStep

@[expose] public section

/-! Physical affine transport for all input points and all reflections. -/

namespace Reflection
open Finset
variable {K : Type*} [Field K] [DecidableEq K]

def move (a u : K) (x : K) := a + u*x

def copy (A : Finset K) (a u : K) := A.image (move a u)

omit [DecidableEq K] in
lemma inj_move (a : K) {u : K} (hu : u ≠ 0) : Function.Injective (move a u) :=
  fun _ _ he => mul_left_cancel₀ hu (add_left_cancel he)

lemma copy_card (A : Finset K) (a : K) {u : K} (hu : u ≠ 0) :
    (copy A a u).card = A.card := card_image_of_injective _ (inj_move a hu)

lemma copy_copy (A : Finset K) (a u b v : K) :
    copy (copy A a u) b v = copy A (b+v*a) (v*u) := by
  rw [copy,copy,copy,image_image]
  apply image_congr
  intro x _
  simp only [Function.comp_apply,move]
  ring

lemma copy_values (A : Finset K) (a u : K) :
    values (copy A a u) = copy (values A) a u := by
  ext t
  simp only [values,copy,mem_image,mem_product,Prod.exists]
  constructor
  · rintro ⟨_,_,⟨⟨x,hx,rfl⟩,⟨y,hy,rfl⟩⟩,rfl⟩
    exact ⟨_,⟨x,y,⟨hx,hy⟩,rfl⟩,by unfold move; ring⟩
  · rintro ⟨_,⟨x,y,⟨hx,hy⟩,rfl⟩,rfl⟩
    exact ⟨_,_,⟨⟨x,hx,rfl⟩,⟨y,hy,rfl⟩⟩,by unfold move; ring⟩

lemma copy_free {A : Finset K} (h : Free A) (a : K) {u : K} (hu : u ≠ 0) :
    Free (copy A a u) := by
  intro x hx y hy z hz he
  obtain ⟨x,hx',rfl⟩ := mem_image.mp hx
  obtain ⟨y,hy',rfl⟩ := mem_image.mp hy
  obtain ⟨z,hz',rfl⟩ := mem_image.mp hz
  apply congrArg
  apply h _ hx' _ hy' _ hz'
  apply inj_move a hu
  refine add_right_cancel (b := a) ?_
  calc
    _ = move a u x + move a u z := by unfold move; ring
    _ = move a u y + move a u y := he
    _ = _ := by unfold move; ring

lemma move_r (A : Finset K) (a : K) {u d e : K} (hu : u ≠ 0) (he : u*d = e) :
    r (copy A a u) e = r A d := by
  suffices {x ∈ copy A a u | x+e ∈ copy A a u} = copy (tails A d) a u by
    unfold r
    rw [this,copy_card _ _ hu]
    rfl
  ext t
  constructor
  · intro ht
    obtain ⟨ht,hv⟩ := mem_filter.mp ht
    obtain ⟨x,hx,rfl⟩ := mem_image.mp ht
    obtain ⟨y,hy,heq⟩ := mem_image.mp hv
    have he' : y = x+d := by
      apply inj_move a hu
      rw [heq, ← he]
      unfold move
      ring
    exact mem_image.mpr ⟨x,mem_filter.mpr ⟨hx,he' ▸ hy⟩,rfl⟩
  · intro ht
    obtain ⟨x,hx,rfl⟩ := mem_image.mp ht
    obtain ⟨hx,hv⟩ := mem_filter.mp hx
    refine mem_filter.mpr ⟨mem_image_of_mem _ hx, mem_image.mpr ⟨x+d,hv,?_⟩⟩
    rw [← he]
    unfold move
    ring

lemma unmove {A C : Finset K} {a u : K} (hu : u ≠ 0) (h : copy A a u = C) :
    A = copy C (-(u⁻¹*a)) u⁻¹ := by
  rw [← h,copy_copy,neg_add_cancel,inv_mul_cancel₀ hu]
  rw [copy,show move (0 : K) 1 = id by ext x; simp [move],image_id]

end Reflection
