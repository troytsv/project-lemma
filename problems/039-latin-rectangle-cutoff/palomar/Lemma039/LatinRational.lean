module

public import Lemma039.LatinStationary
public import Mathlib.Data.Rat.BigOperators

@[expose] public section

open Finset LatinPhase
noncomputable section
namespace LatinCalibration

def Fraction (x : ℝ) : Prop := ∃ q : ℚ, (q:ℝ) = x

namespace Fraction

variable {x y : ℝ}

theorem nat (n : ℕ) : Fraction n := ⟨n,by simp⟩
theorem zero : Fraction 0 := ⟨0,by simp⟩
theorem one : Fraction 1 := ⟨1,by simp⟩
theorem two : Fraction 2 := ⟨2,by norm_num⟩
theorem three : Fraction 3 := ⟨3,by norm_num⟩

theorem add (hx : Fraction x) (hy : Fraction y) : Fraction (x+y) := by
  obtain ⟨r,rfl⟩ := hx
  obtain ⟨s,rfl⟩ := hy
  exact ⟨r+s,by simp⟩

theorem sub (hx : Fraction x) (hy : Fraction y) : Fraction (x-y) := by
  obtain ⟨r,rfl⟩ := hx
  obtain ⟨s,rfl⟩ := hy
  exact ⟨r-s,by simp⟩

theorem mul (hx : Fraction x) (hy : Fraction y) : Fraction (x*y) := by
  obtain ⟨r,rfl⟩ := hx
  obtain ⟨s,rfl⟩ := hy
  exact ⟨r*s,by simp⟩

theorem div (hx : Fraction x) (hy : Fraction y) : Fraction (x/y) := by
  obtain ⟨r,rfl⟩ := hx
  obtain ⟨s,rfl⟩ := hy
  exact ⟨r/s,by simp⟩

theorem neg (hx : Fraction x) : Fraction (-x) := by
  obtain ⟨r,rfl⟩ := hx
  exact ⟨-r,by simp⟩

theorem sum {I : Type*} (A : Finset I) {f : I → ℝ} (hf : ∀ i, Fraction (f i)) :
    Fraction (∑ i ∈ A, f i) := by
  choose g h using hf
  exact ⟨∑ i ∈ A, g i, by rw [Rat.cast_sum]; exact sum_congr rfl fun i _ => h i⟩

theorem proj {E : Type*} [Fintype E] [DecidableEq E] (τ : E → E) (a c : E) :
    Fraction (projection τ a c) := by
  have d (i : E) : Fraction (delta a i) := by unfold delta; split; exact one; exact zero
  exact (((d c).add (d (τ c))).div two).sub (one.div (nat _))

end Fraction

variable {I : Type*} [Fintype I]

def ExactWeights (μ : Law I) := ∀ i, Fraction (μ.w i)

/-- Stationarity imposes no irrational coefficients on rational transition data. -/
theorem stationary [Nonempty I] (P : I → I → ℝ) (pos : ∀ i j, 0 ≤ P i j)
    (total : ∀ i, ∑ j, P i j = 1) :
    ∃ μ : Law I, (∀ j, ∑ i, μ.w i * P i j = μ.w j) ∧
      ((∀ i j, Fraction (P i j)) → ExactWeights μ) := by
  by_cases h : ∀ i j, Fraction (P i j)
  · unfold Fraction at h
    choose Q hQ using h
    have nn (i j : I) : 0 ≤ Q i j :=
      (Rat.cast_nonneg (K := ℝ)).mp (by rw [hQ i j]; exact pos i j)
    have sum1 (i : I) : ∑ j, Q i j = 1 := by
      apply (Rat.cast_injective (α := ℝ))
      simp only [Rat.cast_sum,hQ,Rat.cast_one,total]
    obtain ⟨w,hw,hw1,st⟩ := invariant_weights Q nn sum1
    have ht : ∑ i, (w i:ℝ) = 1 := by rw [← Rat.cast_sum,hw1,Rat.cast_one]
    refine ⟨⟨fun i => w i,fun i => Rat.cast_nonneg.mpr (hw i),ht⟩,fun j => ?_,
      fun _ i => ⟨w i,rfl⟩⟩
    have e := congrArg (fun r : ℚ => (r:ℝ)) (st j)
    simp only [Rat.cast_sum,Rat.cast_mul,hQ] at e
    exact e
  · obtain ⟨w,hw,hw1,st⟩ := invariant_weights P pos total
    exact ⟨⟨w,hw,hw1⟩,st,fun bad => (h bad).elim⟩

end LatinCalibration
end
