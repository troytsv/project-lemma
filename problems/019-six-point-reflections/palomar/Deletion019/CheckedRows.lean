module

public import Deletion019.NormalizePath

@[expose] public section

namespace SharedD
open Finset Modular019 Score27Pilot Score27Path

def checked (xs : List ℕ) : Bool :=
  xs.length == 6 && xs.all (fun n => n ≤ 47) && moduli.all (fun p => rejects p xs)

theorem excludes {K : Type} [Field K] [DecidableEq K] (p : ℕ) [CharP K p]
    (hp : p = 0 ∨ p.Prime ∧ 29 ≤ p) {xs : List ℕ} (h : checked xs = true) :
    ¬ ExactScores (points K xs) := by
  intro H
  simp only [checked,Bool.and_eq_true,beq_iff_eq,List.all_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨hlen,hb⟩,hmods⟩ := h
  have hreject := hmods _ (effective_mem p hp)
  unfold rejects at hreject
  rw [count_eq K p xs hb,H.score] at hreject
  have hex : xs.any (fun z => count (effective p) (xs.erase z) != 22) = true := hreject
  obtain ⟨z,hz,hfalse⟩ := List.any_eq_true.mp hex
  rw [count_eq K p (xs.erase z) (fun _ hy => hb _ (List.mem_of_mem_erase hy)),
    erase_points K xs hlen H.card z hz,H.erased _ ((mem_points K).mpr ⟨z,hz,rfl⟩)] at hfalse
  contradiction

theorem no_image {K : Type} [Field K] [DecidableEq K] (p : ℕ) [CharP K p]
    (hp : p = 0 ∨ p.Prime ∧ 29 ≤ p) {xs : List ℕ} (h : checked xs = true)
    {A : Finset K} (H : ExactScores A) {a d : K} (hd : d ≠ 0)
    (eq : points K xs = A.image (fun z => a+d*z)) : False := by
  apply excludes (K := K) p hp h
  rw [eq]
  apply H.map
  · intro z w he
    exact mul_left_cancel₀ hd (add_left_cancel he)
  · intros
    ring

#print axioms excludes
#print axioms no_image
end SharedD
