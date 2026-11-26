import Mathlib.Tactic

/-! The sixteen historical six-element blocks on twenty points, doubled
to twelve points per block on forty points. Bits are indexed from zero. -/
namespace CoverForty

def witnessMasks : Array Nat := #[50384835, 3224571840, 3237752835, 13098812364, 13741572096, 51741920268, 52546253760, 206966882367, 210436620336, 219043544112, 257761001520, 824888573955, 825451809795, 827905339404, 892282601475, 1030792938480]

def witnessContains (i : Fin 16) (p : Fin 40) : Bool := (witnessMasks[i.val]!).testBit p.val

def witnessBlock (i : Fin 16) : Finset (Fin 40) :=
  Finset.univ.filter (fun p => witnessContains i p = true)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
theorem witnessSizes : ∀ i : Fin 16, (witnessBlock i).card = 12 := by decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
theorem witnessAllPairs :
    ∀ a b : Fin 40, ∃ i : Fin 16, witnessContains i a = true ∧ witnessContains i b = true := by
  decide

theorem sixteen_block_cover : ∃ B : Fin 16 → Finset (Fin 40),
    (∀ i, (B i).card = 12) ∧ ∀ a b, a ≠ b → ∃ i, a ∈ B i ∧ b ∈ B i := by
  refine ⟨witnessBlock, witnessSizes, ?_⟩
  intro a b _
  obtain ⟨i,ha,hb⟩ := witnessAllPairs a b
  exact ⟨i, by simpa [witnessBlock] using ha, by simpa [witnessBlock] using hb⟩

#print axioms sixteen_block_cover
end CoverForty
