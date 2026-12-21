import Mathlib.Data.Fin.VecNotation
import NoEight

open Finset
namespace Stars15.Small

open Envelope Envelope.Original

private def cardTypes : Fin 15 → Edge := ![
  {0,4,7,11},
  {0,5,8,10},
  {1,3,7,10},
  {1,4,8,9},
  {1,5,6,11},
  {2,3,8,11},
  {2,4,6,10},
  {2,5,7,9},
  {0,1,2,13,14},
  {3,4,5,13,14},
  {3,4,5,12,14},
  {6,7,8,12,14},
  {6,7,8,12,13},
  {9,10,11,12,13},
  {0,3,6,9,12}]

private def copies : Fin 15 → ℕ := ![5,5,5,5,5,5,5,5,8,6,2,7,1,8,5]

private def extraType : Edge := {1,2,4,5,12,13}

set_option maxHeartbeats 4200000 in
private theorem read_table :
    (∀ i j, cardTypes i = cardTypes j → i = j) ∧
    (∀ i j, 0 < (cardTypes i ∩ cardTypes j).card) ∧
    (∀ i, 0 < copies i) ∧ (∑ i, copies i) = 77 ∧
    (∀ x : Site, (∑ i ∈ univ.filter (fun i => x ∈ cardTypes i), copies i) = 23) ∧
    (univ.filter (fun i => (cardTypes i).card = 4)).card = 8 ∧
    extraType.card = 6 ∧
    (∀ i, (cardTypes i).card < 6 ∧ 0 < (extraType ∩ cardTypes i).card) ∧
    (∀ x ∈ extraType,
      (univ.filter (fun i => (cardTypes i).card = 4 ∧ x ∈ cardTypes i)).card ≠ 2) := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel

/-- A system with eight four-sets attains 77/23. The six-set meets
    all positive types and misses the ninth row of the completion. -/
theorem example77 :
    ∃ (s : Family) (n : Edge → ℕ) (U : Edge),
      s.card = 15 ∧ (∀ p ∈ s, 0 < n p) ∧ (∀ p ∈ s, ∀ q ∈ s, (p ∩ q).Nonempty) ∧
      (∑ p ∈ s, n p) = 77 ∧ (∀ x, (∑ p ∈ star s x, n p) = 23) ∧
      (fours s).card = 8 ∧ U.card = 6 ∧ U ∉ s ∧
      (∀ p ∈ s, (U ∩ p).Nonempty) ∧ (∀ i ∈ U, deg (fours s) i ≠ 2) := by
  obtain ⟨inj,meet,pos,mass,loads,eight,six,out,miss⟩ := read_table
  let s := univ.image cardTypes
  let n := fun p => copies (Function.invFun cardTypes p)
  have ci : Function.Injective cardTypes := fun _ _ eq => inj _ _ eq
  have atType (i) : n (cardTypes i) = copies i := by
    dsimp only [n]
    rw [Function.leftInverse_invFun ci i]
  have inS (p) (hp : p ∈ s) : ∃ i, cardTypes i = p := by
    obtain ⟨i,_,e⟩ := mem_image.mp hp
    exact ⟨i,e⟩
  have sum (T : Finset (Fin 15)) : ∑ p ∈ T.image cardTypes, n p = ∑ i ∈ T, copies i := by
    rw [sum_image ci.injOn]
    exact sum_congr rfl (fun i _ => atType i)
  have card (T : Finset (Fin 15)) : (T.image cardTypes).card = T.card := card_image_of_injective _ ci
  refine ⟨s,n,extraType,?_,?_,?_,(sum _).trans mass,?_,?_,six,?_,?_,?_⟩
  · rw [show s = univ.image cardTypes from rfl,card,card_univ,Fintype.card_fin]
  · intro p hp
    obtain ⟨i,rfl⟩ := inS p hp
    rw [atType];exact pos _
  · intro p hp q hq
    obtain ⟨i,rfl⟩ := inS p hp
    obtain ⟨j,rfl⟩ := inS q hq
    exact card_pos.mp (meet i j)
  · intro x
    unfold star s
    rw [filter_image,sum]
    exact loads _
  · unfold fours s
    rw [filter_image,card]
    exact eight
  · intro e
    obtain ⟨i,h⟩ := inS _ e
    exact (out i).1.ne ((congrArg Finset.card h).trans six)
  · intro p hp
    obtain ⟨i,rfl⟩ := inS p hp
    exact card_pos.mp (out i).2
  · intro i hi
    unfold deg star fours s
    rw [filter_filter,filter_image,card]
    exact miss i hi

end Stars15.Small
