import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Algebra.CharP.Lemmas

/-! Binary words of length n with coordinate indices in the cyclic group of order n. -/
namespace TriplePeriod

open Module

abbrev Bit := ZMod 2
abbrev Word (n : ℕ) := ZMod n → Bit

variable {n : ℕ}

/-- A positive shift reads the old letters beginning at s. -/
def move (s : ℕ) : Module.End Bit (Word n) where
  toFun x := fun i => x (i + s)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp] theorem move_at (s : ℕ) (x : Word n) (i : ZMod n) :
    move s x i = x (i + s) := rfl

def Covers (U : Submodule Bit (Word n)) : Prop :=
  ∀ x : Word n, ∃ s : ℕ, move s x ∈ U

def Exact (n h : ℕ) [NeZero n] : Prop :=
  (∀ U : Submodule Bit (Word n), Covers U → n ≤ finrank Bit U + h) ∧
  (∃ U : Submodule Bit (Word n), Covers U ∧ finrank Bit U + h = n)

def D (n : ℕ) : Module.End Bit (Word n) := move 3 + 1

@[simp] theorem move_zero (x : Word n) : move 0 x = x := by
  funext i
  simp

theorem move_add (s t : ℕ) (x : Word n) :
    move (s + t) x = move s (move t x) := by
  funext i
  simp only [move_at, Nat.cast_add, add_assoc]

theorem move_comm (s t : ℕ) (x : Word n) :
    move s (move t x) = move t (move s x) := by
  rw [← move_add, ← move_add, Nat.add_comm]

theorem D_apply (x : Word n) : D n x = move 3 x + x := rfl

theorem D_succ (h : ℕ) (x : Word n) :
    (D n ^ (h+1)) x = move 3 ((D n ^ h) x) + (D n ^ h) x := by
  rw [pow_succ']
  rfl

theorem D_move (s h : ℕ) (x : Word n) :
    (D n ^ h) (move s x) = move s ((D n ^ h) x) := by
  induction h with
  | zero => rfl
  | succ h ih => rw [D_succ, D_succ, ih, move_comm 3 s, map_add]

/-- Position i on the cyclic word, with natural indices read modulo n. -/
def spike (n i : ℕ) : Word n := fun j => if j = (i : ZMod n) then 1 else 0

/-- The background hypotheses for the upper and lower estimates. -/
structure Period (n M : ℕ) : Prop where
  nz : 0 < M
  length : n = 3 * M
  nil : ∀ x : Word n, (D n ^ M) x = 0

/-- Only binary length three times a power of two is asserted. -/
def Target : Prop := ∀ a : ℕ, Exact (3 * 2 ^ a) (min (2 ^ a) 3)

end TriplePeriod
