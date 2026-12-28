module

public import Lemma039.Mixture
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Data.Rat.Cast.Lemmas
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset

@[expose] public section

open Finset LatinPhase
noncomputable section
namespace LatinRealize

variable {n : ℕ}

def precedes (f : Fin n → ℝ) (c : Bool) (x y : Fin n) : Prop :=
  f x < f y ∨ (f x = f y ∧ (if c then y < x else x < y))

def initial (f : Fin n → ℝ) (c : Bool) (x : Fin n) : Finset (Fin n) := by
  classical
  exact univ.filter (fun y => precedes f c y x)

def mass (f : Fin n → ℝ) (x : Fin n) : ℝ := ∑ y, credit (f y) (f x)
def tied (f : Fin n → ℝ) (x : Fin n) := univ.filter (fun y => f y = f x)
def tieSize (f : Fin n → ℝ) (x : Fin n) : ℝ := (tied f x).card

def pos (P : Equiv.Perm (Fin n)) (x : Fin n) : ℝ := (P x).val + (1:ℝ)/2
def gap (P : Equiv.Perm (Fin n)) (x y : Fin n) : ℝ := |pos P x - pos P y|

end LatinRealize
