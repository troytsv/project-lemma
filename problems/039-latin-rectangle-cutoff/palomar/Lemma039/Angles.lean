module

public import Lemma039.CorePhase

@[expose] public section

open Finset
noncomputable section
namespace LatinPhase

def Period (x y : ℝ) := ∃ z : ℤ, x = y + z

namespace Period
variable {x y u v : ℝ}

theorem refl (x : ℝ) : Period x x := ⟨0, by simp⟩

theorem symm (h : Period x y) : Period y x := by
  obtain ⟨i,rfl⟩ := h
  exact ⟨-i, by simp⟩

theorem trans (h : Period x y) (g : Period y u) : Period x u := by
  obtain ⟨i,rfl⟩ := h
  obtain ⟨j,rfl⟩ := g
  exact ⟨j+i, by rw [Int.cast_add, add_assoc]⟩

theorem neg (h : Period x y) : Period (-x) (-y) := by
  obtain ⟨i,rfl⟩ := h
  exact ⟨-i, by rw [Int.cast_neg]; ring⟩

theorem add (h : Period x y) (g : Period u v) : Period (x+u) (y+v) := by
  obtain ⟨i,rfl⟩ := h
  obtain ⟨j,rfl⟩ := g
  exact ⟨i+j, by rw [Int.cast_add]; ring⟩

theorem sub (h : Period x y) (g : Period u v) : Period (x-u) (y-v) := by
  simpa only [sub_eq_add_neg] using h.add g.neg

theorem twice (h : Period x y) : Period (2*x) (2*y) := by
  simpa only [two_mul] using h.add h

theorem beta_eq (h : Period x y) : beta x = beta y := by
  obtain ⟨i,rfl⟩ := h
  rw [beta_add_int]

theorem folded_eq (h : Period x y) : folded x = folded y := by
  obtain ⟨i,rfl⟩ := h
  rw [folded_add_int]

end Period

variable {m : ℕ}

def arg (x : ZMod m) : ℝ := (x.val : ℝ)/m

theorem arg_zero (m : ℕ) : arg (0 : ZMod m) = 0 := by simp [arg]

variable [NeZero m]

theorem arg_nat (m : ℕ) [NeZero m] (j : ℕ) :
    Period (j / (m:ℝ)) (arg (j : ZMod m)) := by
  have hm : (m:ℝ) ≠ 0 := by exact_mod_cast NeZero.ne m
  refine ⟨(j/m : ℕ), ?_⟩
  rw [arg,ZMod.val_natCast,Int.cast_natCast]
  field_simp
  have ht : ((j % m:ℕ):ℝ) + (m:ℝ) * ((j/m:ℕ):ℝ) = j := by
    exact_mod_cast Nat.mod_add_div j m
  linarith only [ht]

theorem arg_add (x y : ZMod m) : Period (arg x + arg y) (arg (x+y)) := by
  simpa only [Nat.cast_add, add_div, ZMod.natCast_zmod_val, arg] using
    arg_nat m (x.val+y.val)

theorem arg_neg (x : ZMod m) : Period (-arg x) (arg (-x)) := by
  have h := arg_add x (-x)
  rw [add_neg_cancel, arg_zero] at h
  simpa only [zero_sub, add_sub_cancel_left] using (h.symm.sub (Period.refl (arg x)))

theorem arg_sub (x y : ZMod m) : Period (arg x - arg y) (arg (x-y)) := by
  rw [sub_eq_add_neg, sub_eq_add_neg]
  exact ((Period.refl _).add (arg_neg _)).trans (arg_add _ _)

theorem arg_twice (x : ZMod m) : Period (2*arg x) (arg (2*x)) := by
  rw [two_mul, two_mul]
  exact arg_add x x

end LatinPhase
end
