module

public import Lemma029.Family
public import Lemma029.Cycle

@[expose] public section

noncomputable section
open Classical Finset
namespace NutInc

open Nut19

variable {n : ℕ} [NeZero n]

theorem aroundRow (hn : 3≤n) (f : ZMod n → ℝ) (i : ZMod n) :
    row near f i = f (i-1) + f (i+1) := by
  have hne : i-1 ≠ i+1 := by
    intro e
    have t : (-1:ZMod n) = 1 := by linear_combination e
    have := ZMod.neg_one_eq_one_iff.mp t
    omega
  have eq (j : ZMod n) : (if near i j then f j else 0) =
      (if j=i-1 then f j else 0) + (if j=i+1 then f j else 0) := by
    have h : near i j ↔ j=i-1 ∨ j=i+1 := by
      unfold near
      rw [eq_sub_iff_add_eq,eq_comm (a:=j+1),or_comm]
    by_cases a : j=i-1 <;> by_cases b : j=i+1 <;> simp_all
  rw [row]; simp_rw [eq]; rw [sum_add_distrib]; simp

theorem oddGood (hn : 3≤n) (o : Odd n) : Good (near (n:=n)) 2 := by
  refine ⟨fun _ _ e => Or.symm e,by norm_num,fun h k => near_two h k,?_,?_⟩
  · intro i; rw [aroundRow hn]; norm_num
  · intro f h i
    apply odd_cycle_zero o f _ i
    intro j; rw [← aroundRow hn]; exact h j

end NutInc
