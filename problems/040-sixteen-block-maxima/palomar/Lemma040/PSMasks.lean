module

public import Lemma040.SLData
public import Lemma040.NinthBits
public import Mathlib.Data.Finset.Range

@[expose] public section

/- The following finite-set bridge uses the proofs in pricelean28/Physical,
   in a distinct namespace. Neither of the unrelated modules named Physical
   is needed here. The bitplane implementation itself is imported unchanged. -/
namespace Capacity16.Pencil7.Pay
open Column Finset
set_option autoImplicit false
set_option maxHeartbeats 950000

/-- Labels 0 through 15, with 0 at the low bit. -/
def cells (x : Nat) : Finset Nat := (range 16).filter (fun i => x.testBit i)

theorem mem_cells {x i : Nat} : i ∈ cells x ↔ i < 16 ∧ x.testBit i = true := by
  simp [cells]

private theorem bits_realize (S : Finset Nat) (n : Nat) :
    ∃ x < 2^n, ∀ i < n, x.testBit i = true ↔ i ∈ S := by
  induction n with
  | zero => exact ⟨0,by decide,by simp⟩
  | succ n ih =>
    obtain ⟨x,hx,matchx⟩ := ih
    rw [Nat.pow_succ]
    by_cases h : n ∈ S
    · refine ⟨2^n+x, by omega, ?_⟩
      intro i hi
      rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hi) with rfl|hlt
      · rw [Nat.testBit_two_pow_add_eq, Nat.testBit_lt_two_pow hx]
        simp [h]
      · rw [Nat.testBit_two_pow_add_gt hlt]
        exact matchx i hlt
    · refine ⟨x, by omega, ?_⟩
      intro i hi
      rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hi) with rfl|hlt
      · simp [Nat.testBit_lt_two_pow hx,h]
      · exact matchx i hlt

theorem represent (S : Finset Nat) (hs : S ⊆ range 16) :
    ∃ x < 2^16, cells x = S := by
  obtain ⟨x,hx,e⟩ := bits_realize S 16
  refine ⟨x,hx,?_⟩
  ext i
  rw [mem_cells]
  exact ⟨fun h => (e i h.1).mp h.2, fun h =>
    ⟨mem_range.mp (hs h), (e i (mem_range.mp (hs h))).mpr h⟩⟩

private theorem tally_sum (ps : List Nat) (x : Nat) :
    tally x ps = ∑ i ∈ range ps.length, if x.testBit i then ps.reverse[i]?.getD 0 else 0 := by
  induction ps with
  | nil => simp [tally]
  | cons p ps ih =>
    rw [tally, ih, List.length_cons, sum_range_succ, List.reverse_cons]
    congr 1
    · apply sum_congr rfl
      intro i hi
      rw [List.getElem?_append_left (by simpa using hi)]
    · simp

theorem cost_sum (p : List Nat) (len : p.length = 16) (x : Nat) :
    cost p x = ∑ i ∈ cells x, p[i]?.getD 0 := by
  rw [cost, tally_sum, List.length_reverse, len, List.reverse_reverse, cells, sum_filter]

theorem count_card (x : Nat) : count x = (cells x).card := by
  rw [count,cost_sum _ (by decide), Finset.card_eq_sum_ones]
  apply sum_congr rfl
  intro i hi
  have h := (mem_cells.mp hi).1
  rw [List.getElem?_replicate, ite_eq_left h]
  rfl

theorem intersects_iff (x m : Nat) :
    intersects x m ↔ (cells x ∩ cells m).Nonempty := by
  simp only [intersects, Finset.Nonempty,mem_inter,mem_cells]
  exact ⟨fun ⟨i,h,hx,hm⟩ => ⟨i,⟨h,hx⟩,h,hm⟩, fun ⟨i,⟨h,hx⟩,_,hm⟩ => ⟨i,h,hx,hm⟩⟩

/-- The seven original rows in the order of surcharge coefficients. -/
def masks : List Nat := [1313,1162,786,2146,2316,1108,676]
def tag (j : Nat) : Nat := masks[j]?.getD 0
def pencil (j : Nat) : Mask := cells (tag j)

theorem index_rows : (range 7).image pencil = pencils7 := by decide +kernel
theorem tags : (List.range 7).map tag = masks := by decide +kernel

theorem present {k v r : Nat} {B : Family} {u : Mask → Nat}
    (n : Normal k v r B u) {j : Nat} (hj : j ∈ range 7) :
    pencil j ∈ B ∧ (pencil j).card = 4 := by
  have mem : pencil j ∈ Weighted.fours B := by
    rw [n.grid, ← index_rows]
    exact mem_image_of_mem pencil hj
  exact mem_filter.mp mem

/-- Reconstruct a hit from any of the seven members, with its original index. -/
theorem from_list {m : Nat} (hm : m ∈ masks) : ∃ j ∈ range 7, tag j = m := by
  rw [← tags] at hm
  obtain ⟨j,hj,eq⟩ := List.mem_map.mp hm
  exact ⟨j, mem_range.mpr (List.mem_range.mp hj), eq⟩

end Capacity16.Pencil7.Pay
