module

public import Mixed
public import Coverage

@[expose] public section

namespace Zebra.Six
open Finset

variable {n : ℕ}

def cols (n : ℕ) : Finset (Fin n) := univ.filter (fun j => 2 ≤ j.val % 4)

theorem cols_bound (r : n%4=2) : (cols n).card ≤ n/4*2 := by
  let code := fun j : Fin n => (j.val/4,j.val%2)
  have sub : (cols n).image code ⊆ range (n/4) ×ˢ range 2 := by
    intro p hp
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hp
    have a := (mem_filter.mp hj).2
    simp only [code,mem_product,mem_range]
    constructor <;> omega
  have inj : Set.InjOn code ↑(cols n) := by
    intro i hi j hj eq
    have a := (mem_filter.mp hi).2
    have b := (mem_filter.mp hj).2
    apply Fin.ext
    simp only [code,Prod.mk.injEq] at eq
    omega
  have t := card_le_card sub
  rwa [card_image_of_injOn inj,card_product,card_range,card_range] at t

def marked (n : ℕ) : Finset (Cell 6 n) :=
  (({2,3} : Finset (Fin 6)) ×ˢ univ) ∪ (({1,4} : Finset (Fin 6)) ×ˢ cols n)

theorem size (r : n%4=2) : 2*(marked n).card + 4 ≤ 6*n := by
  unfold marked
  have e := card_union_le (({2,3} : Finset (Fin 6)) ×ˢ (univ : Finset (Fin n)))
    (({1,4} : Finset (Fin 6)) ×ˢ cols n)
  rw [card_product,card_product,card_univ,Fintype.card_fin,
    show ({2,3} : Finset (Fin 6)).card = 2 by decide,
    show ({1,4} : Finset (Fin 6)).card = 2 by decide] at e
  have c := cols_bound r
  omega

theorem member (x : Cell 6 n) : x ∈ marked n ↔
    (x.1.val=2 ∨ x.1.val=3) ∨
    ((x.1.val=1 ∨ x.1.val=4) ∧ 2 ≤ x.2.val%4) := by
  simp [marked,cols,Fin.ext_iff]

def color (x : Cell 6 n) := (x.1.val + x.2.val)%2

theorem edges (a b : Cell 6 n) (m : Move a b) :
    (a ∈ marked n ∨ b ∈ marked n) ∧ color a + color b = 1 := by
  let d := fun (u v : ℕ) => max u v - min u v
  change (d a.1.val b.1.val = 2 ∧ d a.2.val b.2.val = 3) ∨
    (d a.1.val b.1.val = 3 ∧ d a.2.val b.2.val = 2) at m
  unfold d at m
  rw [member,member]
  unfold color
  constructor <;> omega

theorem both (hn : 2 ≤ n) :
    ∃ x ∈ marked n, ∃ y ∈ marked n, color x ≠ color y := by
  refine ⟨(2,⟨0,by omega⟩),?_,(2,⟨1,by omega⟩),?_,?_⟩
  · simp [member]
  · simp [member]
  · simp [color]

theorem parity_upper (r : n%4=2) {m : ℕ} (h : HasZebraPath 6 n m) : m + 4 ≤ 6*n := by
  obtain ⟨f,hf⟩ := h
  have b := mixed_cover hf (marked n) (fun x y e => (edges x y e).1) color
    (fun x y e => (edges x y e).2) (both (by omega))
  have t := size r
  omega

theorem exact_all (n m : ℕ) (hn : 20 ≤ n) :
    HasZebraPath 6 n m ↔ m ≤ Caps.target n := by
  constructor
  · intro h
    unfold Caps.target
    split
    · next r => have u := parity_upper r h; omega
    · have u := upper (by omega) h
      omega
  · intro h
    obtain ⟨f,hf⟩ := Caps.construction n hn
    exact ⟨_,path_shorten h hf⟩

theorem maximum_all (n : ℕ) (hn : 20 ≤ n) :
    IsGreatest {m | HasZebraPath 6 n m} (Caps.target n) :=
  ⟨Caps.construction n hn,fun m h => (exact_all n m hn).mp h⟩

#print axioms cols_bound
#print axioms size
#print axioms member
#print axioms edges
#print axioms both
#print axioms parity_upper
#print axioms exact_all
#print axioms maximum_all
end Zebra.Six
