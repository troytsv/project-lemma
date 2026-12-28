module

public import Lemma040.C16Price

@[expose] public section

namespace Capacity16.Weighted
open Finset
set_option autoImplicit false
set_option maxHeartbeats 650000

variable {k v : Nat} {A : Finset (Finset Nat)} {w : Finset Nat → Nat}

/-- Distinct types of size four, before taking any subfamily. -/
def fours (A : Finset (Finset Nat)) : Finset (Finset Nat) :=
  A.filter fun S => S.card = 4

def fourWeight (A : Finset (Finset Nat)) (w : Finset Nat → Nat) : Nat :=
  ∑ F ∈ fours A, w F

def supersetWeight (A : Finset (Finset Nat)) (w : Finset Nat → Nat) (F : Finset Nat) : Nat :=
  ∑ S ∈ A.filter (fun S => F ⊆ S), w S

theorem hit (h : Weighted k v A w) {S F : Finset Nat} (s : S ∈ A) (f : F ∈ A) :
    w S ≤ (S ∩ F).card * w S := by
  have one : 1 ≤ (S ∩ F).card := card_pos.mpr (h.meet S s F f)
  simpa only [one_mul] using Nat.mul_le_mul_right (w S) one

theorem volume (h : Weighted k v A w) {F : Finset Nat} (f : F ∈ A) :
    v ≤ F.card * k := by
  calc
    v = ∑ S ∈ A, w S := h.total.symm
    _ ≤ ∑ S ∈ A, (S ∩ F).card * w S := sum_le_sum fun _ s => h.hit s f
    _ ≤ _ := h.on_mask F (h.sub F f)

theorem min_four (h : Weighted k v A w) (k3 : 3 ≤ k) (large : 41*k ≤ 12*v)
    {S : Finset Nat} (s : S ∈ A) : 4 ≤ S.card := by
  by_contra small
  have cut := (h.volume s).trans (Nat.mul_le_mul_right k (show S.card ≤ 3 by omega))
  omega

/-- One touch is compulsory. Every superset of F spends three more
    touches on the four labels, for every point with that type. -/
theorem extra (h : Weighted k v A w) {F : Finset Nat} (f : F ∈ A) (size : F.card = 4) :
    v + 3 * supersetWeight A w F ≤ 4 * k := by
  calc
    _ = ∑ S ∈ A, (w S + 3 * (if F ⊆ S then w S else 0)) := by
      rw [supersetWeight,sum_filter,mul_sum,sum_add_distrib,h.total]
    _ ≤ ∑ S ∈ A, (S ∩ F).card * w S := by
      refine sum_le_sum fun S s => ?_
      by_cases sub : F ⊆ S
      · rw [ite_eq_left sub,inter_eq_right.mpr sub,size]
        omega
      · rw [ite_eq_right sub,mul_zero,add_zero]
        exact h.hit s f
    _ ≤ _ := by simpa only [size] using h.on_mask F (h.sub F f)

theorem supersets_le (h : Weighted k v A w) {F : Finset Nat} (f : F ∈ A) (size : F.card = 4) :
    supersetWeight A w F ≤ (4*k - v)/3 := by
  have := h.extra f size
  omega

theorem weight_le (h : Weighted k v A w) {F : Finset Nat} (f : F ∈ A) (size : F.card = 4) :
    w F ≤ (4*k - v)/3 := by
  have incl : F ∈ A.filter (fun S => F ⊆ S) := mem_filter.mpr ⟨f,Subset.rfl⟩
  exact (single_le_sum (f := w) (fun _ _ => Nat.zero_le _) incl).trans (h.supersets_le f size)

theorem lower (h : Weighted k v A w) (k3 : 3 ≤ k) (large : 41*k ≤ 12*v) :
    5*v ≤ 16*k + fourWeight A w := by
  calc
    5*v = ∑ S ∈ A, 5*w S := by rw [← mul_sum,h.total]
    _ ≤ ∑ S ∈ A, (S.card*w S + (if S.card = 4 then w S else 0)) := by
      refine sum_le_sum fun S s => ?_
      have atLeast := h.min_four k3 large s
      by_cases e : S.card = 4
      · rw [ite_eq_left e,e]
        omega
      · rw [ite_eq_right e,add_zero]
        exact Nat.mul_le_mul_right _ (by omega)
    _ ≤ _ := by
      rw [sum_add_distrib,fourWeight,fours,sum_filter]
      exact Nat.add_le_add_right h.incidences _

end Capacity16.Weighted
