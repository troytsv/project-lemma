module

public import Lemma040.Sound
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Range

@[expose] public section

namespace Column
open Finset

/-- Labels 0 through 15, with 0 at the low bit. -/
def cells (x : Nat) : Finset Nat := (range 16).filter (fun i => x.testBit i)

theorem mem_cells {x i : Nat} : i ∈ cells x ↔ i < 16 ∧ x.testBit i = true := by
  simp [cells]

theorem bits_realize (S : Finset Nat) (n : Nat) :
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

theorem tally_sum (ps : List Nat) (x : Nat) :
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

theorem all_sum (p : List Nat) (len : p.length = 16) :
    p.sum = ∑ i ∈ range 16, p[i]?.getD 0 := by
  have aux (ps : List Nat) (h : ps.length ≤ 16) : tally (2^16-1) ps = ps.sum := by
    induction ps with
    | nil => rfl
    | cons a ps ih =>
      rw [List.length_cons] at h
      rw [tally, Nat.testBit_two_pow_sub_one, decide_eq_true (show ps.length < 16 from h),
        ite_eq_left (Eq.refl true), ih (by omega), List.sum_cons, Nat.add_comm]
  have all : cells (2^16-1) = range 16 := by
    ext i
    rw [mem_cells, mem_range, Nat.testBit_two_pow_sub_one, decide_eq_true_eq, and_self]
  have eq := cost_sum p len (2^16-1)
  rw [cost, aux p.reverse (by simp [len]), List.sum_reverse,all] at eq
  exact eq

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

/-- Demand on all listed masks, and independently on every sufficiently
large subset of the 16 labels that meets each listed mask. -/
def Due (ms : List Nat) (S : Finset Nat) : Prop :=
  (∃ v ∈ ms, S = cells v) ∨
    (5 ≤ S.card ∧ ∀ v ∈ ms, (S ∩ cells v).Nonempty)

theorem pay (a b : Nat) (r : Row) (ok : good a b r = true) :
    0 < b ∧ 0 < r.d ∧ r.p.length = 16 ∧
    b * (∑ i ∈ range 16, r.p[i]?.getD 0) ≤ a * r.d ∧
    ∀ S : Finset Nat, S ⊆ range 16 → Due r.fours S → r.d ≤ ∑ i ∈ S, r.p[i]?.getD 0 := by
  simp only [good,budget,listed,Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq,
    List.all_eq_true] at ok
  obtain ⟨⟨⟨⟨⟨⟨⟨hb,hd⟩,hcap⟩,len⟩,ht⟩,costCap⟩,⟨_,small⟩⟩,large⟩ := ok
  rw [all_sum _ len] at costCap
  refine ⟨hb,hd,len,costCap,?_⟩
  intro S sub due
  rcases due with ⟨v,mem,rfl⟩|⟨big,hits⟩
  · rw [← cost_sum _ len]
    exact small v mem
  · obtain ⟨x,hx,rfl⟩ := represent S sub
    rw [← cost_sum _ len]
    apply large_sound _ _ _ len ht hcap large x hx
    · rwa [count_card]
    · exact fun m hm => (intersects_iff x m).mpr (hits m hm)

end Column
