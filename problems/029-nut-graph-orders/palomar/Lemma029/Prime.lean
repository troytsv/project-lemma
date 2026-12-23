module

public import Lemma029.Family
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.LinearAlgebra.Matrix.Nondegenerate
public import Mathlib.Algebra.CharP.Lemmas

@[expose] public section

noncomputable section
open Classical Finset
namespace NutInc

open Matrix
open scoped Matrix

variable {p : ℕ} [Fact p.Prime]
def torus {A : Type} [AddCommGroup A] [DecidableEq A] (S : Finset A) : Rel A := fun i j => j-i ∈ S

namespace Shift

variable {X : Type} [AddCommGroup X] [Fintype X] [DecidableEq X]

def step (p : ℕ) (x : X) : Matrix X X (ZMod p) :=
  Matrix.of fun i j => if j=i+x then 1 else 0

theorem plus (p : ℕ) (x y : X) : step p x * step p y = step p (x+y) := by
  ext i j
  rw [Matrix.mul_apply,sum_eq_single (i+x)]
  · simp [step,add_assoc]
  · intro b _ ne; simp [step,ne]
  · simp

omit [Fintype X] in
theorem base (p : ℕ) : step p (0 : X) = 1 := by
  ext i j
  simp [step,Matrix.one_apply,eq_comm]

theorem shiftPow (p : ℕ) (x : X) (m : ℕ) : step p x ^ m = step p (m • x) := by
  induction m with
  | zero => rw [pow_zero,zero_smul,base]
  | succ m h => rw [pow_succ,h,plus,succ_nsmul]

abbrev Mat (p : ℕ) (X : Type) := Matrix X X (ZMod p)

theorem frobenius (p : ℕ) [Fact p.Prime] (S : Finset X) (f : X → X) :
    (∑ x ∈ S, step p (f x))^p = ∑ x ∈ S, step p (p • f x) := by
  let : CharP (Mat p X) p := by
    constructor
    intro n
    rw [← CharP.cast_eq_zero_iff (ZMod p) p]
    constructor
    · intro e; simpa [Matrix.natCast_apply] using congrArg (fun m : Mat p X => m 0 0) e
    · intro e; ext i j; simp [Matrix.natCast_apply,e]
  induction S using Finset.induction_on with
  | empty => simp [zero_pow (Fact.out : p.Prime).ne_zero]
  | @insert a s ha ih =>
    have c : Commute (step p (f a)) (∑ x ∈ s, step p (f x)) := by
      change _ * _ = _ * _
      rw [mul_sum,sum_mul]
      apply sum_congr rfl
      intro b _; rw [plus,plus,add_comm (f a) (f b)]
    rw [sum_insert ha,add_pow_char_of_commute p c,ih,shiftPow,sum_insert ha]

def table (α : Type) [Zero α] [One α] (S : Finset X) : Matrix X X α :=
  Matrix.of fun i j => if j-i ∈ S then 1 else 0

omit [Fintype X] in
theorem asSum (p : ℕ) (S : Finset X) : table (ZMod p) S = ∑ x ∈ S, step p x := by
  ext i j
  rw [Matrix.sum_apply]
  have eq (x : X) : j=i+x ↔ j-i=x := by rw [sub_eq_iff_eq_add,add_comm]
  simp [table,step,eq]

theorem powers (p : ℕ) [Fact p.Prime] (S : Finset X) (i : ℕ) :
    (table (ZMod p) S)^(p^i) = ∑ x ∈ S, step p (p^i • x) := by
  induction i with
  | zero => simp [asSum]
  | succ i ih =>
    rw [pow_succ, pow_mul,ih,frobenius p S (fun x => p^i • x)]
    simp only [← mul_smul, mul_comm p (p^i)]

theorem transfer (S : Finset X) (d : (table (ZMod p) S).det ≠ 0) :
    faithful (fun i j => j-i ∈ S) := by
  have nz : (table ℝ S).det ≠ 0 := by
    have map (α : Type) [CommRing α] :
        (Int.castRingHom α) (table ℤ S).det = (table α S).det := by
      rw [RingHom.map_det]
      congr 1; ext i j; by_cases a : j-i ∈ S <;> simp [table,a]
    intro e; apply d
    rw [← map ℝ] at e
    rw [← map (ZMod p)]
    change ((table ℤ S).det:ℝ) = 0 at e
    have t : (table ℤ S).det=0 := by exact_mod_cast e
    rw [t,map_zero]
  intro f h i
  have k : table ℝ S *ᵥ f = 0 := by
    ext j
    rw [Pi.zero_apply,← h j]
    apply sum_congr rfl
    intro l _
    by_cases m : l-j ∈ S <;> simp [table,m]
  exact congrFun (Matrix.eq_zero_of_mulVec_eq_zero nz k) i

end Shift

open Shift

theorem fieldInj {A : Type} [Field A] [Fintype A] [DecidableEq A] [CharP A p]
    (S : Finset A) (nz : (S.card : ZMod p) ≠ 0) : faithful (torus S) := by
  apply transfer (p:=p) S
  have eq : (table (ZMod p) S)^p = (S.card : ZMod p) • (1 : Mat p A) := by
    have t := powers p S 1
    simp only [pow_one,nsmul_eq_mul,CharP.cast_eq_zero A p,zero_mul,base,sum_const] at t
    refine t.trans ?_
    ext i j; simp [Matrix.smul_apply,Matrix.natCast_apply,Matrix.one_apply,mul_ite]
  intro e
  have z := congrArg Matrix.det eq
  rw [Matrix.det_pow,e,zero_pow (Fact.out : p.Prime).ne_zero,
    Matrix.det_smul,Matrix.det_one,mul_one] at z
  exact pow_ne_zero _ nz z.symm

end NutInc
