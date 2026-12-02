import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.Fin

namespace Design16.LeePrefix

open Finset
abbrev Block := Finset (Fin 15)

def A : Block := {0,1,2,3,4,5}
def B : Block := {6,7,8,9,10,11}
def C : Block := {0,1,2,12,13,14}
def D : Block := {3,4,5,6,7,8}
def E : Block := {0,1,9,10,11,12}
def F : Block := {2,3,6,7,13,14}
def G : Block := {0,4,5,8,9,12}
def closeFive : Block := {9,10,11,12,13,14}

def sameHistory (path : List Block) (i j : Fin 15) : Bool :=
  path.all fun b => decide ((i ∈ b) ↔ (j ∈ b))

def acceptable (path : List Block) (p last b : Block) : Bool :=
  !(path.contains b) &&
  path.all (fun a => decide (a = last ∨ (a ∩ b).card = 2 ∨ (a ∩ b).card = 3 ∨
                            (a = A ∧ Disjoint a b))) &&
  path.all (fun a => path.all (fun c => decide (a = c ∨ (a ∩ c ∩ b).card ≤ 2))) &&
  decide (∀ i ∈ p, ∀ j ∈ p, i < j → sameHistory path i j = true → j ∈ b → i ∈ b)

def choices (path : List Block) (p last : Block) : Finset Block :=
  (((p.powersetCard 3).image (fun r => (univ \ (p ∪ last)) ∪ r)).filter
    fun b => acceptable path p last b = true)

theorem acceptable_of {path : List Block} {p last b : Block} (fresh : b ∉ path)
    (pairs : ∀ a ∈ path, a = last ∨ (a ∩ b).card = 2 ∨ (a ∩ b).card = 3 ∨
      (a = A ∧ Disjoint a b))
    (trips : ∀ a ∈ path, ∀ c ∈ path, a = c ∨ (a ∩ c ∩ b).card ≤ 2)
    (order : ∀ i ∈ p, ∀ j ∈ p, i < j → sameHistory path i j = true → j ∈ b → i ∈ b) :
    acceptable path p last b = true := by
  simp [acceptable, fresh, List.all_eq_true]
  exact ⟨⟨pairs, by simpa only [inter_assoc] using trips⟩, order⟩

theorem first_anchor (b : Block) (hc : b.card = 6)
    (ord : ∀ i j : Fin 15, i < j → j ∈ b → i ∈ b) : b = A := by
  apply eq_of_subset_of_card_le _ (by rw [hc]; decide)
  intro x hx
  by_contra hxA
  have reach : ∀ x : Fin 15, x ∉ A → ∀ y ∈ insert 6 A, y = x ∨ y < x := by decide
  have incl : insert (6 : Fin 15) A ⊆ b := by
    intro y hy
    rcases reach x hxA y hy with rfl | hlt
    · exact hx
    · exact ord y x hlt hx
  have large : (insert (6 : Fin 15) A).card = 7 := by decide
  have := card_le_card incl
  omega

theorem second_anchor (b : Block) (hc : b.card = 6) (disj : Disjoint A b)
    (ord : ∀ i j : Fin 15, i < j → (i ∈ A ↔ j ∈ A) → j ∈ b → i ∈ b) : b = B := by
  apply eq_of_subset_of_card_le _ (by rw [hc]; decide)
  intro x hx
  by_contra hxB
  have hxA : x ∉ A := fun h => disjoint_left.mp disj h hx
  have reach : ∀ x : Fin 15, x ∉ A → x ∉ B → ∀ y ∈ insert 12 B,
      y = x ∨ (y < x ∧ y ∉ A) := by decide
  have incl : insert (12 : Fin 15) B ⊆ b := by
    intro y hy
    rcases reach x hxA hxB y hy with rfl | ⟨hlt, hnot⟩
    · exact hx
    · exact ord y x hlt (by simp [hxA, hnot]) hx
  have large : (insert (12 : Fin 15) B).card = 7 := by decide
  have := card_le_card incl
  omega

theorem candidate_mem (path : List Block) (p last b : Block)
    (hnext : b = (univ \ (p ∪ last)) ∪ (p ∩ b)) (hcard : (p ∩ b).card = 3)
    (h : acceptable path p last b = true) : b ∈ choices path p last := by
  apply mem_filter.mpr
  refine ⟨mem_image.mpr ⟨p ∩ b, mem_powersetCard.mpr ⟨inter_subset_left, hcard⟩, hnext.symm⟩, h⟩

set_option maxRecDepth 8000
set_option maxHeartbeats 8000000

theorem extendTwo : choices [A,B] A B = {C} := by decide
theorem extendThree : choices [A,B,C] B C = {D} := by decide
theorem extendFour : choices [A,B,C,D] C D = {E, closeFive} := by decide
theorem extendFive : choices [A,B,C,D,E] D E = {F} := by decide
theorem extendSix : choices [A,B,C,D,E,F] E F = {G} := by decide

end Design16.LeePrefix
