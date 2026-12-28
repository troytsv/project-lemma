module

public import Mathlib.NumberTheory.LegendreSymbol.AddCharacter
public import Mathlib.RingTheory.RootsOfUnity.Complex
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Positivity

@[expose] public section

open Finset
noncomputable section
namespace LatinDisc

def chi (p : ℕ) [Fact p.Prime] : AddChar (ZMod p) ℂ :=
  AddChar.zmodChar p (Complex.isPrimitiveRoot_exp p (NeZero.ne p)).pow_eq_one

variable {p : ℕ} [Fact p.Prime]

theorem chi_norm (x : ZMod p) : ‖chi p x‖ = 1 := by
  have hp : 0 < ringChar (ZMod p) := by rw [ringChar.eq (ZMod p) p]; exact NeZero.pos p
  exact Complex.norm_eq_one_of_mem_rootsOfUnity ((chi p).val_mem_rootsOfUnity x hp)

theorem chi_conj (x : ZMod p) : (starRingEnd ℂ) (chi p x) = chi p (-x) := by
  have h : 0 < ringChar (ZMod p) := by rw [ringChar.eq (ZMod p) p]; exact NeZero.pos p
  rw [AddChar.starComp_apply h, AddChar.inv_apply]

theorem orth (b : ZMod p) :
    (∑ x : ZMod p, chi p (x*b)) = if b = 0 then (p : ℂ) else 0 := by
  have h : AddChar.IsPrimitive (chi p) :=
    AddChar.zmodChar_primitive_of_primitive_root p (Complex.isPrimitiveRoot_exp p (NeZero.ne p))
  rw [AddChar.sum_mulShift b h, ZMod.card]
  split <;> simp

def hat (z : ZMod p → ℂ) (i : ZMod p) : ℂ :=
  (∑ s, z s * chi p (-(i*s))) / (p : ℂ)

def coeff (g : ZMod p → ZMod p → ℂ) (i j : ZMod p) : ℂ :=
  hat (fun t => hat (fun s => g s t) i) j

def mass (g : ZMod p → ZMod p → ℂ) : ℝ := ∑ i, ∑ j, ‖coeff g i j‖

def mode (i j s t : ZMod p) : ℂ := chi p (i*s + j*t)

def err (r : ZMod p) (g : ZMod p → ZMod p → ℂ) : ℂ :=
  (∑ s : ZMod p, g s (r*s)) / (p : ℂ) -
  (∑ s : ZMod p, ∑ t : ZMod p, g s t) / (p : ℂ) / (p : ℂ)

theorem mass_nonneg (g : ZMod p → ZMod p → ℂ) : 0 ≤ mass g :=
  sum_nonneg (fun _ _ => sum_nonneg (fun _ _ => norm_nonneg _))

end LatinDisc
