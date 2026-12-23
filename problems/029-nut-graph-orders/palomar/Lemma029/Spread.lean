module

public import Lemma029.Prime
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

@[expose] public section

noncomputable section
open Classical Finset
namespace NutInc

open Matrix
open scoped Matrix

namespace Shift

variable {A B : Type} [Field A] [Field B] [Fintype A] [Fintype B]
variable [DecidableEq A] [DecidableEq B] {p : ℕ} [Fact p.Prime]

def both (A B : Type) [Field A] [Field B] [Fintype A] [Fintype B]
    [DecidableEq A] [DecidableEq B] : Finset (A × B) :=
  (univ.erase 0) ×ˢ (univ.erase 0)

private theorem cliqueMod {U : Type} [Fintype U] [DecidableEq U]
    (size : (Fintype.card U : ZMod p) ≠ 1) (f : U → ZMod p)
    (z : ∀ i : U, (∑ j, if j ≠ i then f j else 0) = 0) (u : U) : f u = 0 := by
  have h (i : U) : f i = ∑ j, f j := by
    trans (∑ j, if j ≠ i then (0:ZMod p) else f j) + (∑ j, if j ≠ i then f j else 0)
    · rw [z i]; simp
    · rw [← sum_add_distrib]
      exact sum_congr rfl (fun j _ => by by_cases e : j=i <;> simp [e])
  have e : (∑ j, f j) = ∑ _i : U, ∑ j, f j := sum_congr rfl (fun j _ => h j)
  rw [sum_const,card_univ,nsmul_eq_mul] at e
  rw [h u]
  exact (mul_eq_zero.mp (show ((Fintype.card U:ZMod p)-1)*(∑ j, f j) = 0 by
    rw [sub_mul,one_mul,e.symm,sub_self])).resolve_left (sub_ne_zero.mpr size)

theorem bothInj (a : (Fintype.card A : ZMod p) ≠ 1) (b : (Fintype.card B : ZMod p) ≠ 1)
    (f : A × B → ZMod p) (z : table (ZMod p) (both A B) *ᵥ f = 0) : f = 0 := by
  have e (i : A) (j : B) :
      (∑ k : A, if k ≠ i then (∑ l : B, if l ≠ j then f (k,l) else 0) else 0) = 0 := by
    refine Eq.trans ?_ (congrFun z (i,j))
    rw [mulVec,dotProduct,Fintype.sum_prod_type]
    apply sum_congr rfl
    intro k _
    by_cases eq : k=i <;> simp [table,both,eq,sub_eq_zero]
  funext x
  exact cliqueMod b (fun j => f (x.1,j))
    (fun j => cliqueMod a (fun k => ∑ l, if l ≠ j then f (k,l) else 0) (fun i => e i j) x.1) x.2

def spread {X : Type} [AddCommGroup X] (p : ℕ) (z : ℕ × X) : X := p^z.1 • z.2

theorem cover (S : Finset (A × B)) (p d : ℕ) [Fact p.Prime]
    (size : d*S.card = (Fintype.card A-1)*(Fintype.card B-1))
    (nonzero : ∀ z ∈ range d ×ˢ S, spread p z ∈ both A B)
    (inj : Set.InjOn (spread (X:=A × B) p) (↑(range d ×ˢ S) : Set (ℕ × A × B))) :
    (∑ i ∈ range d, (table (ZMod p) S)^(p^i)) = table (ZMod p) (both A B) := by
  simp only [powers]
  rw [asSum,← Finset.sum_product']
  have im : (range d ×ˢ S).image (spread p) = both A B := by
    apply eq_of_subset_of_card_le
    · exact image_subset_iff.mpr nonzero
    · rw [card_image_of_injOn inj,card_product,card_range,size]
      simp [both,card_erase_of_mem]
  rw [← im,sum_image inj]; rfl

theorem spreadInj (S : Finset (A × B)) (p d : ℕ) [Fact p.Prime]
    (a : (Fintype.card A : ZMod p) ≠ 1) (b : (Fintype.card B : ZMod p) ≠ 1)
    (eq : (∑ i ∈ range d, (table (ZMod p) S)^(p^i)) = table (ZMod p) (both A B)) :
    faithful (fun i j => j-i ∈ S) := by
  apply transfer (p:=p) S
  apply isUnit_iff_ne_zero.mp
  apply (Matrix.isUnit_iff_isUnit_det _).mp
  apply Matrix.mulVec_injective_iff_isUnit.mp
  intro f g e
  apply sub_eq_zero.mp
  apply bothInj a b
  rw [← eq,sum_mulVec]
  apply sum_eq_zero
  intro i _
  obtain ⟨m,h⟩ := Nat.exists_eq_succ_of_ne_zero (pow_ne_zero i (Fact.out : p.Prime).ne_zero)
  rw [h,pow_succ,← mulVec_mulVec,mulVec_sub,e,sub_self,mulVec_zero]

end Shift

end NutInc
