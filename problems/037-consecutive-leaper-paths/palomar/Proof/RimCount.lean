/- Count a union of two strips and then restrict the same calculation to
   each of the two possible coordinate parities of an odd square. -/
module

public import Proof.SquareNames
public import Mathlib.Tactic.Ring

@[expose] public section

namespace Thin.Square
open Finset

private theorem indexed_count {n : ℕ} (U : Finset (Fin n)) (k : ℕ) (f : ℕ → ℕ)
    (inj : ∀ i j, f i=f j → i=j)
    (fits : ∀ i, i<k → f i<n)
    (list : ∀ x, x ∈ U ↔ ∃ i, i<k ∧ f i=x.val) : U.card=k := by
  let g (i : Fin k) : Fin n := ⟨f i.val,fits _ i.isLt⟩
  have one : Function.Injective g := by
    intro i j h
    exact Fin.ext (inj _ _ (congrArg Fin.val h))
  have all : U=univ.image g := by
    ext x
    rw [list,mem_image]
    constructor
    · rintro ⟨i,hi,e⟩
      exact ⟨⟨i,hi⟩,mem_univ _,Fin.ext e⟩
    rintro ⟨i,_,e⟩
    exact ⟨i.val,i.isLt,congrArg Fin.val e⟩
  rw [all,card_image_of_injective _ one,card_univ,Fintype.card_fin]

private theorem strips {n : ℕ} (U V A B : Finset (Fin n)) (ua : A ⊆ U) (vb : B ⊆ V) :
    (A ×ˢ V ∪ U ×ˢ B).card + A.card*B.card =
      A.card*V.card + U.card*B.card := by
  have both : A ×ˢ V ∩ U ×ˢ B=A ×ˢ B := by
    ext p
    simp only [mem_inter,mem_product]
    exact ⟨fun h => ⟨h.1.1,h.2.2⟩,fun h => ⟨⟨h.1,vb h.2⟩,⟨ua h.1,h.2⟩⟩⟩
  have h := card_union_add_card_inter (A ×ˢ V) (U ×ˢ B)
  rw [both,card_product,card_product,card_product] at h
  exact h

open scoped Classical in
private noncomputable def strip (r : ℕ) :=
  (univ : Finset (Fin (3*r+1))).filter (fun x => mid r x.val)

private theorem in_strip {r : ℕ} (x : Fin (3*r+1)) :
    x ∈ strip r ↔ mid r x.val := by
  classical
  simp [strip]

private theorem strip_card (r : ℕ) : (strip r).card=r+1 := by
  apply indexed_count _ _ (fun i => r+i)
  · intro i j e; omega
  · intro i hi; omega
  intro x
  rw [in_strip]
  unfold mid
  constructor
  · intro h
    exact ⟨x.val-r,by omega,by omega⟩
  rintro ⟨i,hi,e⟩
  omega

theorem covered_count (r : ℕ) :
    (covered r).card + r*(r+1) = 2*(r+1)*(3*r+1) - (r+1) := by
  have eq : (strip r) ×ˢ univ ∪ univ ×ˢ (strip r) = covered r := by
    ext p
    simp only [mem_union,mem_product,in_strip,mem_univ,and_true,true_and,covered,mem_select,rim]
  have h := strips univ univ (strip r) (strip r) (subset_univ _) (subset_univ _)
  rw [eq,strip_card,card_univ,Fintype.card_fin,Nat.mul_comm (3*r+1) (r+1)] at h
  rw [Nat.mul_assoc,Nat.two_mul,← h,Nat.add_mul r 1 (r+1),Nat.one_mul]
  omega

private def tint (r a : ℕ) :=
  (univ : Finset (Fin (3*r+1))).filter (fun x => x.val%2=a)

private theorem in_tint {r a : ℕ} (x : Fin (3*r+1)) :
    x ∈ tint r a ↔ x.val%2=a := by simp [tint]

private theorem stride_two {n : ℕ} (U : Finset (Fin n)) (l u a k : ℕ)
    (low : l%2=0) (par : a<2) (start : l+a≤u) (stop : u<n)
    (len : k=(u-(l+a))/2+1)
    (descr : ∀ x, x ∈ U ↔ x.val%2=a ∧ l≤x.val ∧ x.val≤u) : U.card=k := by
  apply indexed_count _ _ (fun i => l+a+2*i)
  · intro i j e; omega
  · intro i hi; omega
  intro x
  rw [descr]
  constructor
  · intro h
    exact ⟨(x.val-(l+a))/2,by omega,by omega⟩
  rintro ⟨i,hi,e⟩
  omega

private theorem colours {r : ℕ} (hr : 3≤r) (he : r%2=0) :
    (tint r 0).card=3*(r/2)+1 ∧ (tint r 1).card=3*(r/2) ∧
    (tint r 0 ∩ strip r).card=r/2+1 ∧ (tint r 1 ∩ strip r).card=r/2 := by
  have whole (a : ℕ) (ha : a<2) : (tint r a).card=(3*r-a)/2+1 := by
    refine stride_two _ 0 (3*r) a _ rfl ha (by omega) (by omega) (by omega) ?_
    intro x
    rw [in_tint]
    have b := x.isLt
    omega
  have central (a : ℕ) (ha : a<2) : (tint r a ∩ strip r).card=(2*r-(r+a))/2+1 := by
    refine stride_two _ r (2*r) a _ he ha (by omega) (by omega) rfl ?_
    intro x
    rw [mem_inter,in_tint,in_strip,mid]
  rw [whole 0 (by decide),whole 1 (by decide),central 0 (by decide),central 1 (by decide)]
  omega

private noncomputable def wing (r a b : ℕ) :=
  (tint r a ∩ strip r) ×ˢ (tint r b) ∪ (tint r a) ×ˢ (tint r b ∩ strip r)

private theorem in_wing {r a b : ℕ} (p : Sq r) :
    p ∈ wing r a b ↔ rim p ∧ p.1.val%2=a ∧ p.2.val%2=b := by
  simp only [wing,mem_union,mem_product,mem_inter,in_tint,in_strip,rim]
  tauto

private theorem wing_card (r a b : ℕ) :
    (wing r a b).card + (tint r a ∩ strip r).card * (tint r b ∩ strip r).card =
      (tint r a ∩ strip r).card * (tint r b).card +
      (tint r a).card * (tint r b ∩ strip r).card :=
  strips (tint r a) (tint r b) (tint r a ∩ strip r) (tint r b ∩ strip r)
    (fun _ h => (mem_inter.mp h).1) (fun _ h => (mem_inter.mp h).1)

private theorem odd_split (r : ℕ) :
    (coveredOdd r).card=(wing r 0 1).card + (wing r 1 0).card := by
  have both : wing r 0 1 ∪ wing r 1 0=coveredOdd r := by
    ext p
    rw [mem_union,in_wing,in_wing,coveredOdd,mem_select]
    have h : (p.1.val+p.2.val)%2=1 ↔
        (p.1.val%2=0 ∧ p.2.val%2=1) ∨ (p.1.val%2=1 ∧ p.2.val%2=0) := by omega
    rw [shade,h]
    tauto
  have dis : wing r 0 1 ∩ wing r 1 0=∅ := by
    apply eq_empty_of_forall_notMem
    intro p h
    rw [mem_inter,in_wing,in_wing] at h
    have bad : (0 : ℕ)=1 := h.1.2.1.symm.trans h.2.2.1
    omega
  have eq := card_union_add_card_inter (wing r 0 1) (wing r 1 0)
  rwa [both,dis,card_empty,Nat.add_zero] at eq

private theorem dark_square {r : ℕ} (he : r%2=0) :
    (dark r).card=(tint r 1 ∩ strip r).card * (tint r 1 ∩ strip r).card := by
  have eq : dark r=(tint r 1 ∩ strip r) ×ˢ (tint r 1 ∩ strip r) := by
    ext p
    simp only [dark,mem_select,core,mem_product,mem_inter,in_tint,in_strip,mid]
    omega
  rw [eq,card_product]

theorem evenCapacity {r : ℕ} (hr : 3≤r) (he : r%2=0) :
    2*((coveredOdd r).card + 2*(dark r).card) + 2*r+2=2*(r+1)*(3*r+1) := by
  obtain ⟨e,o,f,g⟩ := colours hr he
  have h := wing_card r 0 1
  have j := wing_card r 1 0
  rw [f,g,e,o] at h j
  let q := r/2
  have a : (wing r 0 1).card=5*q*q+3*q := by
    have rhs : (q+1)*(3*q)+(3*q+1)*q=5*q*q+3*q+(q+1)*q := by ring
    exact Nat.add_right_cancel (h.trans rhs)
  have b : (wing r 1 0).card=5*q*q+3*q := by
    have rhs : q*(3*q+1)+(3*q)*(q+1)=5*q*q+3*q+q*(q+1) := by ring
    exact Nat.add_right_cancel (j.trans rhs)
  rw [odd_split,a,b,dark_square he,g]
  have eq : r=2*q := by dsimp only [q]; omega
  change 2*((5*q*q+3*q+(5*q*q+3*q)) + 2*(q*q)) + 2*r+2=2*(r+1)*(3*r+1)
  rw [eq]
  ring

end Thin.Square
