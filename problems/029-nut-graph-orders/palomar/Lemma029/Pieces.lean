module

public import Lemma029.Linked
public import Mathlib.FieldTheory.Finite.Basic

@[expose] public section

noncomputable section
open Classical Finset
namespace NutInc


namespace Link

structure Part {A : Type} [Field A] (X : Finset A) (u : ℕ) : Prop where
  card : X.card = u
  unit : ∀ x ∈ X, x ≠ 0
  exp : ∀ x ∈ X, x^u = 1
  prod : ∀ x ∈ X, ∀ y ∈ X, x*y ∈ X

theorem parts (A : Type) [Field A] [Fintype A] (u : ℕ) (h : u ∣ Fintype.card A - 1) :
    ∃ X : Finset A, Part X u := by
  obtain ⟨g,og⟩ := IsCyclic.exists_ofOrder_eq_natCard (α:=Aˣ)
  rw [Nat.card_eq_fintype_card,Fintype.card_units] at og
  have dv : u ∣ orderOf g := og.symm ▸ h
  let H := Subgroup.zpowers (g ^ (orderOf g / u))
  let e : H ↪ A := ⟨fun x => x.val.val,fun _ _ m => Subtype.ext (Units.ext m)⟩
  have c : Fintype.card H = u := by
    rw [Fintype.card_zpowers]
    exact orderOf_pow_orderOf_div (orderOf_pos g).ne' dv
  refine ⟨univ.map e,by rw [card_map,card_univ,c],?_,?_,?_⟩
  · intro x a; obtain ⟨y,_,rfl⟩ := mem_map.mp a; exact y.val.ne_zero
  · intro x a; obtain ⟨y,_,rfl⟩ := mem_map.mp a
    have t : y ^ Fintype.card H = 1 := pow_card_eq_one
    rw [c] at t
    exact congrArg (fun z : H => z.val.val) t
  · intro x a y b
    obtain ⟨z,_,rfl⟩ := mem_map.mp a
    obtain ⟨w,_,rfl⟩ := mem_map.mp b
    exact mem_map.mpr ⟨z*w,mem_univ _,rfl⟩

variable {A B : Type} [Field A] [Field B]
variable [DecidableEq A] [DecidableEq B]
variable {u v : ℕ} {X : Finset A} {Y : Finset B}

def join (X : Finset A) (Y : Finset B) : Finset (A × B) :=
  X ×ˢ Y ∪ (X ×ˢ Y).image Neg.neg

theorem joined {z : A × B} : z ∈ join X Y ↔ z ∈ X ×ˢ Y ∨ -z ∈ X ×ˢ Y := by
  simp [join,neg_eq_iff_eq_neg]

theorem joinNeg (z : A × B) (e : z ∈ join X Y) : -z ∈ join X Y := by
  simpa only [joined,neg_neg,or_comm] using e

theorem joinCard (a : Part X u) (b : Part Y v) (o : Odd u) (ne : (-1:A) ≠ 1) :
    (join X Y).card = 2*u*v := by
  have disjoint : Disjoint (X ×ˢ Y) ((X ×ˢ Y).image Neg.neg) := by
    apply disjoint_left.mpr
    intro z m e
    obtain ⟨x,h,rfl⟩ := mem_image.mp e
    have contra := a.exp _ (mem_product.mp m).1
    rw [Prod.fst_neg,o.neg_pow,a.exp _ (mem_product.mp h).1] at contra
    exact ne contra
  rw [join,card_union_of_disjoint disjoint,card_image_of_injective _ neg_injective,
    card_product,a.card,b.card]; ring

theorem joinMul (a : Part X u) (b : Part Y v) (z : A × B) (h : z ∈ join X Y)
    (w : A × B) (e : w ∈ join X Y) : z*w ∈ join X Y := by
  have mul : ∀ x ∈ X ×ˢ Y, ∀ y ∈ X ×ˢ Y, x*y ∈ X ×ˢ Y := by
    intro x hx y hy
    obtain ⟨p,q⟩ := mem_product.mp hx
    obtain ⟨t,r⟩ := mem_product.mp hy
    exact mem_product.mpr ⟨a.prod _ p _ t,b.prod _ q _ r⟩
  rw [joined]
  rcases (joined.mp h) with h|h <;> rcases (joined.mp e) with e|e
  · exact .inl (mul _ h _ e)
  · exact .inr (by simpa only [mul_neg] using mul _ h _ e)
  · exact .inr (by simpa only [neg_mul] using mul _ h _ e)
  · exact .inl (by simpa only [neg_mul_neg] using mul _ h _ e)

theorem joinUnit [Fintype A] [Fintype B] (a : Part X u) (b : Part Y v) (z : A × B)
    (h : z ∈ join X Y) : z ∈ Shift.both A B := by
  have t (x : A × B) (e : x ∈ X ×ˢ Y) : x.1 ≠ 0 ∧ x.2 ≠ 0 :=
    ⟨a.unit _ (mem_product.mp e).1,b.unit _ (mem_product.mp e).2⟩
  simp [Shift.both]
  rcases joined.mp h with h|h
  · exact t _ h
  · simpa using t _ h

end Link

end NutInc
