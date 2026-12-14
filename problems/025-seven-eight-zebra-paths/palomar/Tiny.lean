module

public import Tight

@[expose] public section

namespace ShortSix
open Zebra Finset
set_option maxHeartbeats 6000000
set_option maxRecDepth 40000
set_option synthInstance.maxSize 512
set_option synthInstance.maxHeartbeats 500000

theorem tiny1 : ∀ a0 : Cell6 1, ∀ a1, Move a0 a1 → False := by decide +kernel

theorem upper1 {k} (p : HasZebraPath 6 1 k) : k ≤ 1 := by
  by_contra! bad
  obtain ⟨q,hq⟩ := p
  obtain ⟨f,h⟩ : HasZebraPath 6 1 2 := ⟨_,path_shorten (by omega) hq⟩
  exact tiny1 (f 0) (f 1) (h.2 0 1 rfl)
#print axioms upper1

theorem tiny2 : ∀ a0 : Cell6 2, ∀ a1, Move a0 a1 → False := by decide +kernel

theorem upper2 {k} (p : HasZebraPath 6 2 k) : k ≤ 1 := by
  by_contra! bad
  obtain ⟨q,hq⟩ := p
  obtain ⟨f,h⟩ : HasZebraPath 6 2 2 := ⟨_,path_shorten (by omega) hq⟩
  exact tiny2 (f 0) (f 1) (h.2 0 1 rfl)
#print axioms upper2

theorem tiny3 : ∀ a0 : Cell6 3, ∀ a1, Move a0 a1 → ∀ a2, Move a1 a2 → a2 ≠ a0 → False := by decide +kernel

theorem upper3 {k} (p : HasZebraPath 6 3 k) : k ≤ 2 := by
  by_contra! bad
  obtain ⟨q,hq⟩ := p
  obtain ⟨f,h⟩ : HasZebraPath 6 3 3 := ⟨_,path_shorten (by omega) hq⟩
  exact tiny3 (f 0) (f 1) (h.2 0 1 rfl) (f 2) (h.2 1 2 rfl) (fun e => absurd (h.1 e) (by decide : (2 : Fin 3) ≠ 0))
#print axioms upper3

theorem tiny4 : ∀ a0 : Cell6 4, ∀ a1, Move a0 a1 → ∀ a2, Move a1 a2 → a2 ≠ a0 → ∀ a3, Move a2 a3 → a3 ≠ a1 → ∀ a4, Move a3 a4 → a4 ≠ a2 → ∀ a5, Move a4 a5 → a5 ≠ a3 → False := by decide +kernel

theorem upper4 {k} (p : HasZebraPath 6 4 k) : k ≤ 5 := by
  by_contra! bad
  obtain ⟨q,hq⟩ := p
  obtain ⟨f,h⟩ : HasZebraPath 6 4 6 := ⟨_,path_shorten (by omega) hq⟩
  exact tiny4 (f 0) (f 1) (h.2 0 1 rfl) (f 2) (h.2 1 2 rfl) (fun e => absurd (h.1 e) (by decide : (2 : Fin 6) ≠ 0)) (f 3) (h.2 2 3 rfl) (fun e => absurd (h.1 e) (by decide : (3 : Fin 6) ≠ 1)) (f 4) (h.2 3 4 rfl) (fun e => absurd (h.1 e) (by decide : (4 : Fin 6) ≠ 2)) (f 5) (h.2 4 5 rfl) (fun e => absurd (h.1 e) (by decide : (5 : Fin 6) ≠ 3))
#print axioms upper4

def lab6 (x : Cell6 6) : ℕ :=
  (#[1,2,3,4,5,6,7,8,0,0,9,10,4,0,0,0,0,3,3,0,0,0,0,4,11,12,0,0,13,14,15,16,4,3,17,18] : Array ℕ)[x.1.val*6+x.2.val]?.getD 0
theorem split6 : Separates Move lab6 := by
  unfold Separates
  decide +kernel

theorem upper6 {k} (p : HasZebraPath 6 6 k) : k ≤ 31 := by
  obtain ⟨f,hf⟩ := p
  have b := separator_bound hf lab6 split6
  rw [show ((univ.image lab6).erase 0).card = 18 by decide +kernel,
      show (univ.filter (fun x => lab6 x = 0)).card = 12 by decide +kernel,
      show Fintype.card (Cell 6 6) = 36 by decide +kernel] at b
  omega
#print axioms upper6

def lab8 (x : Cell6 8) : ℕ :=
  (#[1,2,3,0,0,4,5,6,7,8,9,0,0,10,11,12,13,14,0,0,0,0,15,16,3,17,0,0,0,0,18,4,9,19,7,0,0,12,20,10,21,22,13,0,0,16,23,24] : Array ℕ)[x.1.val*8+x.2.val]?.getD 0
theorem split8 : Separates Move lab8 := by
  unfold Separates
  decide +kernel

theorem upper8 {k} (p : HasZebraPath 6 8 k) : k ≤ 41 := by
  obtain ⟨f,hf⟩ := p
  have b := separator_bound hf lab8 split8
  rw [show ((univ.image lab8).erase 0).card = 24 by decide +kernel,
      show (univ.filter (fun x => lab8 x = 0)).card = 16 by decide +kernel,
      show Fintype.card (Cell 6 8) = 48 by decide +kernel] at b
  omega
#print axioms upper8

def center : Finset (Cell6 7) := univ ×ˢ ({2,3,4} : Finset (Fin 7))

theorem upper7 {k} (p : HasZebraPath 6 7 k) : k ≤ 36 := by
  obtain ⟨f,h⟩ := p
  have hit : ∀ x y : Cell6 7, Move x y → x ∈ center ∨ y ∈ center := by decide +kernel
  have mixed : ∃ x ∈ center, ∃ y ∈ center, Six.color x ≠ Six.color y :=
    ⟨(0,2),by decide +kernel,(0,3),by decide +kernel,by decide⟩
  have b := mixed_cover h center hit Six.color (fun x y e => (Six.edges x y e).2) mixed
  exact b.trans (by decide +kernel)

theorem upper10 {k} (p : HasZebraPath 6 10 k) : k ≤ 56 := by
  have := Six.parity_upper (by decide : 10%4=2) p
  omega
#print axioms upper7
#print axioms upper10
end ShortSix
