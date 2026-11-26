import LowTrade
import BranchPrice

namespace CoverForty.LowTrade
open Finset Incidence ElevenCore BranchPrice

/-- Check a trade in a search prefix using two finite arrays of physical slots.
The column tests count both sides numerically, retaining all multiplicities. -/
theorem mask_trade_budget {B : Blocks} (cap : ∀ i, (B i).card ≤ 12)
    (cov : L14.CoversPairs B) {k : ℕ} (slots : Fin k × Bool ↪ Point)
    (left right : Fin k → ℕ) (alignL : ∀ j, row B (slots (j,false)) = maskRow (left j))
    (alignR : ∀ j, row B (slots (j,true)) = maskRow (right j))
    (single : ∀ j y, row B y = row B (slots (j,false)) → y = slots (j,false))
    (fresh : ∀ j, maskRow (right j) ∉ doubledTypes B)
    (four : ∀ j, (maskRow (right j)).card = 4)
    (distinct : Function.Injective (fun j => maskRow (right j)))
    (counts : ∀ i : Block, (univ.filter (fun j => (left j).testBit i.val)).card =
      (univ.filter (fun j => (right j).testBit i.val)).card) :
    (doubledTypes B).card + k ≤ 6 := by
  classical
  let donor : Fin k ↪ Point := ⟨fun j => slots (j,false),fun _ _ h => congrArg Prod.fst (slots.injective h)⟩
  let P := univ.map donor
  let f (x : Point) := if h : ∃ j, donor j = x then slots (h.choose,true) else x
  have shift (j : Fin k) : f (donor j) = slots (j,true) := by
    have h : ∃ t, donor t = donor j := ⟨j,rfl⟩
    simp only [f,dite_eq_left h,donor.injective h.choose_spec]
  have sep (j : Fin k) : slots (j,true) ∉ P := by
    rintro h
    obtain ⟨m,_,eq⟩ := mem_map.mp h
    have b := congrArg Prod.snd (slots.injective eq)
    cases b
  have target (i : Block) :
      (P.filter fun x => f x ∈ B i).card = (univ.filter fun j => (right j).testBit i.val).card := by
    rw [show (P.filter fun x => f x ∈ B i) =
      (univ.filter (fun j => (right j).testBit i.val)).map donor from ?_,card_map]
    ext x
    simp only [P,mem_filter,mem_map,mem_univ,true_and]
    constructor
    · rintro ⟨⟨j,rfl⟩,hj⟩
      refine ⟨j,?_,rfl⟩
      rw [shift] at hj
      exact (mem_maskRow _ _).mp (alignR j ▸ (mem_filter.mpr ⟨mem_univ _,hj⟩ : i ∈ row B (slots (j,true))))
    · rintro ⟨j,hj,rfl⟩
      refine ⟨⟨j,rfl⟩,?_⟩
      rw [shift]
      have h := (mem_maskRow _ _).mpr hj
      rw [← alignR j] at h
      exact (mem_filter.mp h).2
  have source (i : Block) :
      (B i ∩ P).card = (univ.filter fun j => (left j).testBit i.val).card := by
    rw [show B i ∩ P = (univ.filter (fun j => (left j).testBit i.val)).map donor from ?_,card_map]
    ext x
    simp only [P,mem_inter,mem_filter,mem_map,mem_univ,true_and]
    constructor
    · rintro ⟨hit,⟨j,rfl⟩⟩
      refine ⟨j,?_,rfl⟩
      exact (mem_maskRow _ _).mp (alignL j ▸ (mem_filter.mpr ⟨mem_univ _,hit⟩ : i ∈ row B (slots (j,false))))
    · rintro ⟨j,hj,rfl⟩
      have h := (mem_maskRow _ _).mpr hj
      rw [← alignL j] at h
      exact ⟨(mem_filter.mp h).2,⟨j,rfl⟩⟩
  have balance : balanced B P f := fun i => (target i).trans ((counts i).symm.trans (source i).symm)
  have gain := trade_budget cap cov (P := P) (f := f) balance (by
    intro x hx; obtain ⟨j,_,rfl⟩ := mem_map.mp hx; exact single j) (by
    intro x hx; obtain ⟨j,_,rfl⟩ := mem_map.mp hx; rw [shift]; exact sep j) (by
    intro x hx; obtain ⟨j,_,rfl⟩ := mem_map.mp hx; rw [shift,rank,alignR]; exact four j) (by
    intro x hx; obtain ⟨j,_,rfl⟩ := mem_map.mp hx; rw [shift,alignR]; exact fresh j) (by
    intro x hx y hy eq; obtain ⟨j,_,rfl⟩ := mem_map.mp hx; obtain ⟨t,_,rfl⟩ := mem_map.mp hy
    have same : row B (f (donor j)) = row B (f (donor t)) := eq
    rw [shift,shift,alignR,alignR] at same
    exact congrArg donor (distinct same))
  simpa [P] using gain

#print axioms mask_trade_budget
end CoverForty.LowTrade
