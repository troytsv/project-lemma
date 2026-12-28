module

public import Lemma040.S16Matrix

@[expose] public section

namespace Sparse16
open Finset
set_option autoImplicit false
set_option maxHeartbeats 1800000

def incidence (i : Nat) (S : Finset Nat) : Nat := if i ∈ S then 1 else 0

private theorem concrete (F : Finset (Finset Nat)) (w : Finset Nat → ℝ) (i : Nat) :
    load F incidence w i = ∑ S ∈ F, if i ∈ S then w S else 0 := by
  unfold load
  apply sum_congr rfl
  intro S _
  by_cases h : i ∈ S <;> simp [incidence,h]

private theorem hits {F : Finset (Finset Nat)}
    (sub : ∀ S ∈ F, S ⊆ range 16)
    (meet : ∀ S ∈ F, ∀ T ∈ F, (S ∩ T).Nonempty) :
    ∀ S ∈ F, ∃ i ∈ range 16, 0 < incidence i S := by
  intro S hS
  obtain ⟨i,hi⟩ := meet S hS S hS
  have mem := (mem_inter.mp hi).1
  exact ⟨i,sub S hS mem,by simp [incidence,mem]⟩

/-- Cardinality and saturation refer to the same weighting. -/
theorem saturated (F : Finset (Finset Nat)) (v : Finset Nat → ℝ) (k : ℝ)
    (h : (F.filter fun S => 0 < v S).card ≤
      ((range 16).filter fun i => (∑ S ∈ F, if i ∈ S then v S else 0) = k).card) :
    (F.filter fun S => 0 < v S).card ≤ 16 ∧
    ((F.filter fun S => 0 < v S).card = 16 →
      ∀ i ∈ range 16, (∑ S ∈ F, if i ∈ S then v S else 0) = k) := by
  constructor
  · exact (h.trans (card_filter_le _ _)).trans_eq (card_range _)
  · intro full
    rw [full] at h
    exact fill _ ((card_range 16).le.trans h)

/-- Reweight the original family. Self-intersection supplies a positive
entry in each column, even when its starting weight is zero. -/
theorem masks (F : Finset (Finset Nat)) (w : Finset Nat → ℝ) (k : ℝ)
    (_hk : 0 ≤ k)
    (sub : ∀ S ∈ F, S ⊆ range 16)
    (meet : ∀ S ∈ F, ∀ T ∈ F, (S ∩ T).Nonempty)
    (wn : ∀ S ∈ F, 0 ≤ w S)
    (cap : ∀ i ∈ range 16, (∑ S ∈ F, if i ∈ S then w S else 0) ≤ k) :
    ∃ v : Finset Nat → ℝ, (∀ S ∈ F, 0 ≤ v S) ∧
      (∀ i ∈ range 16, (∑ S ∈ F, if i ∈ S then v S else 0) ≤ k) ∧
      (∑ S ∈ F, w S) ≤ (∑ S ∈ F, v S) ∧
      (∀ S ∈ F, w S = 0 → v S = 0) ∧
      (∀ i ∈ range 16, (∑ S ∈ F, if i ∈ S then w S else 0) = k →
        (∑ S ∈ F, if i ∈ S then v S else 0) = k) ∧
      (F.filter fun S => 0 < v S).card ≤
        ((range 16).filter fun i => (∑ S ∈ F, if i ∈ S then v S else 0) = k).card ∧
      (F.filter fun S => 0 < v S).card ≤ 16 ∧
      ((F.filter fun S => 0 < v S).card = 16 →
        ∀ i ∈ range 16, (∑ S ∈ F, if i ∈ S then v S else 0) = k) := by
  have hc : ∀ i ∈ range 16, load F incidence w i ≤ k := by
    simpa only [concrete] using cap
  obtain ⟨v,hv,bound,gain,zeros,tight,count⟩ := matrix F _ incidence k w (hits sub meet) wn hc
  simp only [concrete] at bound tight count
  exact ⟨v,hv,bound,gain,zeros,tight,count,saturated F v k count⟩

/-- An optimizer for the original family. Its comparison ranges over all
feasible competitors, including those with different positive masks. -/
theorem best_masks (F : Finset (Finset Nat)) (k : ℝ) (hk : 0 ≤ k)
    (sub : ∀ S ∈ F, S ⊆ range 16)
    (meet : ∀ S ∈ F, ∀ T ∈ F, (S ∩ T).Nonempty) :
    ∃ v : Finset Nat → ℝ, (∀ S ∈ F, 0 ≤ v S) ∧
      (∀ i ∈ range 16, (∑ S ∈ F, if i ∈ S then v S else 0) ≤ k) ∧
      (∀ u : Finset Nat → ℝ, (∀ S ∈ F, 0 ≤ u S) →
        (∀ i ∈ range 16, (∑ S ∈ F, if i ∈ S then u S else 0) ≤ k) →
        (∑ S ∈ F, u S) ≤ (∑ S ∈ F, v S)) ∧
      (F.filter fun S => 0 < v S).card ≤
        ((range 16).filter fun i => (∑ S ∈ F, if i ∈ S then v S else 0) = k).card ∧
      (F.filter fun S => 0 < v S).card ≤ 16 ∧
      ((F.filter fun S => 0 < v S).card = 16 →
        ∀ i ∈ range 16, (∑ S ∈ F, if i ∈ S then v S else 0) = k) := by
  obtain ⟨v,hv,bound,count,best⟩ := matrix_best F _ incidence k hk (hits sub meet)
  simp only [concrete] at bound count best
  exact ⟨v,hv,bound,best,count,saturated F v k count⟩

end Sparse16
