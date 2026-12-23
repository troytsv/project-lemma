module

public import Lemma029.QuadCounts

@[expose] public section

noncomputable section
open Classical Finset
namespace NutInc

namespace Quad

variable {X Y Z : Type} [Fintype Y] [Fintype Z]

def applyB (C : X → Y → Bool) (g : Y → ℝ) (i : X) : ℝ :=
  ∑ j, if C i j then g j else 0

def coeff (C : X → Y → Bool) (i : X) (j : Y) : ℝ := if C i j then 1 else 0

theorem matrix (C : X → Y → Bool) (g : Y → ℝ) (i : X) :
    applyB C g i = ∑ j, coeff C i j * g j := by
  simp only [applyB,coeff,ite_mul,zero_mul,one_mul]

theorem dot (C : X → Y → Bool) (i j : X) :
    (shared C i j : ℝ) = ∑ y, coeff C i y * coeff C j y := by
  rw [shared,Nat.cast_sum]
  apply sum_congr rfl
  intro y _
  cases a : C i y <;> cases b : C j y <;> simp [a,b,coeff]

theorem total (C : X → Y → Bool) (i : X) (z : ℝ) :
    applyB C (fun _ => z) i = shared C i i * z := by
  rw [matrix,dot,sum_mul]
  apply sum_congr rfl
  intro j _
  cases h : C i j <;> simp [h,coeff]

theorem composition (C : X → Y → Bool) (D : Y → Z → Bool) (f : Z → ℝ) (i : X) :
    applyB C (applyB D f) i = ∑ j, (∑ y, coeff C i y * coeff D y j)*f j := by
  simp only [matrix,mul_sum,← mul_assoc]
  rw [sum_comm]
  simp only [← sum_mul]

theorem dual [Fintype X] (C : X → Y → Bool) (f : X → ℝ) (i : X) :
    applyB C (applyB (flip C) f) i = ∑ j, (shared C i j : ℝ)*f j := by
  simp only [composition,dot,coeff,flip]
  rfl

def along (i : L) (j : Q) : ℕ := ∑ m, if meet i m && flag m j then 1 else 0

theorem Sym.along_eq (a : Sym) (x : L) (y : Q) : along (a.x x) (a.y y) = along x y := by
  unfold along
  rw [← Equiv.sum_comp a.x]
  simp only [a.ok,a.line]

set_option maxHeartbeats 3000000 in
theorem along_base : along 0 0 = 5 ∧ along 0 16 = 2 := by decide +kernel

theorem along_all (x : L) (y : Q) : along x y = if flag x y then 5 else 2 := by
  obtain ⟨a,h,k⟩ := pairs x y
  rw [← a.along_eq,← a.ok,h]
  rcases k with k|k
  · rw [k,along_base.1,saved.2.2.2.2.2.2.1];rfl
  · rw [k,along_base.2,saved.2.2.2.2.2.2.2];rfl

theorem along_real (x : L) (y : Q) :
    ∑ m, coeff meet x m * coeff flag m y = 3*coeff flag x y + 2 := by
  trans (along x y:ℝ)
  · rw [along,Nat.cast_sum]
    apply sum_congr rfl
    intro m _
    cases a : meet x m <;> cases b : flag m y <;> simp [coeff,a,b]
  rw [along_all]; cases h : flag x y <;> norm_num [coeff,h]
end Quad

end NutInc
