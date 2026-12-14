module
public import Mills017.Reconstruct
public import L14.Witness

@[expose] public section
open Finset L14

namespace Mills017

abbrev Slot := Sum (Fin 2) (Fin 4 × Fin 3)
abbrev Word := Fin 4 → Fin 3

def groupSlots (j : Fin 4) : Finset Slot :=
  univ.image (fun k : Fin 3 => Sum.inr (j,k))

def coreSlots : Finset Slot := univ.image (fun i : Fin 2 => Sum.inl i)

def wordSlots (a : Word) : Finset Slot :=
  univ.image (fun j => Sum.inr (j,a j))

theorem wordSlots_mem (a : Word) (j : Fin 4) (k : Fin 3) :
    Sum.inr (j,k) ∈ wordSlots a ↔ a j = k := by simp [wordSlots]

theorem wordSlots_inj : Function.Injective wordSlots := by
  intro a b h
  funext j
  have hm := (wordSlots_mem a j (a j)).2 rfl
  rw [h,wordSlots_mem] at hm
  exact hm.symm

theorem wordSlots_card (a : Word) : (wordSlots a).card = 4 := by
  unfold wordSlots
  rw [card_image_of_injective _]
  · simp
  · intro i j h; exact congrArg Prod.fst (Sum.inr.inj h)

theorem wordSlots_inter (a b : Word) :
    (wordSlots a ∩ wordSlots b).card = (univ.filter (fun j => a j = b j)).card := by
  let f (j : Fin 4) : Slot := Sum.inr (j,a j)
  have hset : wordSlots a ∩ wordSlots b = (univ.filter (fun j => a j = b j)).image f := by
    ext x
    rcases x with i | ⟨j,k⟩
    · simp [wordSlots,f]
    · simp [wordSlots,f]; aesop
  rw [hset, card_image_of_injective _]
  intro i j h; exact congrArg Prod.fst (Sum.inr.inj h)

def named : Slot → Fin 14
  | .inl i => ![0,13] i
  | .inr (j,k) => (![![4,8,10],![3,9,6],![12,1,2],![5,7,11]] : Fin 4 → Fin 3 → Fin 14) j k

def originalName (i : Fin 14) : Slot :=
  ![Sum.inl 0, Sum.inr (2,1), Sum.inr (2,2), Sum.inr (1,0),
    Sum.inr (0,0), Sum.inr (3,0), Sum.inr (1,2), Sum.inr (3,1),
    Sum.inr (0,1), Sum.inr (1,1), Sum.inr (0,2), Sum.inr (3,2),
    Sum.inr (2,0), Sum.inl 1] i

def namedEquiv : Slot ≃ Fin 14 where
  toFun := named
  invFun := originalName
  left_inv := by decide
  right_inv := by decide

/-- Match the abstract split-plane template to the table already checked by 001. -/
theorem named_witness (p : Edge) (hp : p ∈ witness) :
    (∃ j : Fin 3, p = namedEquiv.finsetCongr (groupSlots j.castSucc ∪ coreSlots)) ∨
    (∃ i : Fin 2, p = namedEquiv.finsetCongr (insert (Sum.inl i) (groupSlots 3))) ∨
    ∃ a ∈ splitPlaneWords, p = namedEquiv.finsetCongr (wordSlots a) := by
  obtain ⟨i,_,rfl⟩ := mem_image.mp hp
  revert i
  decide

end Mills017
