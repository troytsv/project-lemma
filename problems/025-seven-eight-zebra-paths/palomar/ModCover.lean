module

public import Mark

@[expose] public section

namespace Splice
open Zebra Finset

variable {n : ℕ}

def bundle (i j : Fin 8) (s : Finset (Fin n)) : Finset (Cell 8 n) :=
  ({i,j} : Finset (Fin 8)) ×ˢ s

theorem bundle_size (i j : Fin 8) (s : Finset (Fin n)) (h : i≠j) :
    (bundle i j s).card = 2*s.card := by simp [bundle, h]

def gaps (a x : ℕ) := (x+6-a)%6 < 2
instance (a x : ℕ) : Decidable (gaps a x) := by unfold gaps; infer_instance
def inner (a n : ℕ) := (univ : Finset (Fin n)).filter fun i => ¬ gaps a i.val
def outer (a n : ℕ) := (univ : Finset (Fin n)).filter fun i => i.val+3<n ∧ gaps a (i.val+3)

def marked8 (a n : ℕ) : Finset (Cell 8 n) :=
  bundle 3 4 univ ∪ bundle 2 5 (inner a n) ∪ bundle 0 7 (outer a n)

theorem budget (a : ℕ) (ha : a ≤ 1) (hn : 8 ≤ n) :
    (inner a n).card + (outer a n).card + 2 ≤ n := by
  let A := (inner a n).image Fin.val
  let B := (outer a n).image (fun x => x.val+3)
  let C : Finset ℕ := {a, a+1}
  have ca : A.card = (inner a n).card := card_image_of_injective _ Fin.val_injective
  have cb : B.card = (outer a n).card :=
    card_image_of_injective _ (by intro x y h; exact Fin.ext (Nat.add_right_cancel h))
  have cc : C.card=2 := by simp [C]
  have ax (i) (h : i ∈ A) : i<n ∧ ¬gaps a i := by
    obtain ⟨x,hx,rfl⟩ := mem_image.mp h
    exact ⟨x.isLt,(mem_filter.mp hx).2⟩
  have bx (i) (h : i ∈ B) : 3 ≤ i ∧ i<n ∧ gaps a i := by
    obtain ⟨x,hx,rfl⟩ := mem_image.mp h
    exact ⟨by omega,(mem_filter.mp hx).2⟩
  have ab : Disjoint A B := disjoint_left.mpr fun i p q => (ax i p).2 (bx i q).2.2
  have abc : Disjoint (A ∪ B) C := by
    apply disjoint_left.mpr
    intro i hu hc
    simp [C] at hc
    rcases mem_union.mp hu with h|h
    · have bad := (ax i h).2
      unfold gaps at bad
      omega
    · have lo := (bx i h).1
      omega
  have sub : A ∪ B ∪ C ⊆ range n := by
    intro i hi
    rw [mem_range]
    rcases mem_union.mp hi with h|h
    · rcases mem_union.mp h with p|p
      · exact (ax i p).1
      · exact (bx i p).2.1
    · simp [C] at h
      omega
  have c := card_le_card sub
  rwa [card_union_of_disjoint abc,card_union_of_disjoint ab,ca,cb,cc,card_range] at c

theorem cap (a : ℕ) (ha : a≤1) (hn : 8 ≤ n) : (marked8 a n).card+4 ≤ 4*n := by
  have u := card_union_le (bundle 3 4 (univ : Finset (Fin n))) (bundle 2 5 (inner a n))
  have v := card_union_le (bundle 3 4 univ ∪ bundle 2 5 (inner a n)) (bundle 0 7 (outer a n))
  rw [bundle_size 3 4 _ (by decide),bundle_size 2 5 _ (by decide),card_univ,Fintype.card_fin] at u
  rw [bundle_size 0 7 _ (by decide)] at v
  have := budget a ha hn
  unfold marked8
  omega

theorem member8 (a : ℕ) (x : Cell 8 n) : x ∈ marked8 a n ↔
    ((x.1.val=3 ∨ x.1.val=4) ∨ ((x.1.val=2 ∨ x.1.val=5) ∧ ¬ gaps a x.2.val)) ∨
    ((x.1.val=0 ∨ x.1.val=7) ∧ x.2.val+3<n ∧ gaps a (x.2.val+3)) := by
  simp only [marked8,bundle,inner,outer,mem_union,mem_product,mem_insert,mem_singleton,mem_filter,mem_univ,true_and,and_true,Fin.ext_iff]
  rfl

theorem hit8 (a : ℕ) (ha : a≤1) (res : n%6=2*a+2) (x y : Cell 8 n) (e : Move x y) :
    x ∈ marked8 a n ∨ y ∈ marked8 a n := by
  let d := fun (u v : ℕ) => max u v - min u v
  change (d x.1.val y.1.val = 2 ∧ d x.2.val y.2.val = 3) ∨
    (d x.1.val y.1.val = 3 ∧ d x.2.val y.2.val = 2) at e
  unfold d at e
  rw [member8,member8]
  unfold gaps
  omega

theorem eight_marked (n m : ℕ) (hn : 10 ≤ n) (hr : n%6=2 ∨ n%6=4) :
    Physical.existsPath 8 n m ↔ m+8 ≤ 8*n := by
  let a := (n%6-2)/2
  have ha : a ≤ 1 := by unfold a; omega
  have res : n%6=2*a+2 := by unfold a; omega
  constructor
  · intro h
    obtain ⟨f,p⟩ := (Physical.sameDomain _ _ _).mp h
    have both : ∃ x ∈ marked8 a n, ∃ y ∈ marked8 a n, col x ≠ col y := by
      refine ⟨(3,⟨0,by omega⟩),?_,(4,⟨0,by omega⟩),?_,?_⟩ <;> simp [member8,col]
    have b := mixed_cover p _ (hit8 a ha res) col flip both
    have u := cap a ha (show 8 ≤ n by omega)
    omega
  · intro h
    apply (all8 n m ?_).1
    rw [eight,ite_eq_left (show 9 ≤ n by omega)]
    split_ifs <;> omega
#print axioms eight_marked
end Splice

