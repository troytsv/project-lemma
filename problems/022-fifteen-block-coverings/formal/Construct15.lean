import Frame15
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Sigma

open Finset
namespace Stars15.Inverse

/- Point types of the 2011 de Heer–Muir (81,24,2) cover in the La Jolla
   archive. The lists give the block indices containing one point, grouped
   by identical incidence. The first nine are affine-plane point stars. -/
private def seed : Fin 21 → List ℕ := ![
  [0,1,2,3], [0,4,5,6], [0,7,8,9],
  [1,4,7,10], [1,6,8,11], [2,4,9,11],
  [2,5,8,10], [3,5,7,11], [3,6,9,10],
  [0,10,11,12,13], [0,10,11,12,14], [0,10,11,13,14],
  [1,5,9,12,13], [1,5,9,12,14], [1,5,9,13,14],
  [2,6,7,12,13], [2,6,7,12,14], [2,6,7,13,14],
  [3,4,8,12,13], [3,4,8,12,14], [3,4,8,13,14]]

private def copies : Fin 21 → ℕ :=
  ![5,5,5,5,5,5,5,5,5, 2,5,2, 3,5,1, 3,1,5, 4,1,4]

private theorem seed_size : ∑ j, copies j = 81 := by decide +kernel

set_option maxHeartbeats 2000000 in
private theorem seed_load : ∀ i : Fin 15,
    (∑ j ∈ univ.filter (fun j => i.val ∈ seed j), copies j) = 24 := by decide +kernel

set_option maxHeartbeats 2000000 in
private theorem seed_meet : ∀ j l : Fin 21, ∃ i : Fin 15,
    i.val ∈ seed j ∧ i.val ∈ seed l := by decide +kernel

/-- Replicate every point of the 81-point cover the same number of times. -/
theorem construct {v k : ℕ} (hk : 0 < k) (hr : 8*v = 27*k) (h : 24 ∣ k) :
    ∃ B : Fin 15 → Finset (Fin v), (∀ i, (B i).card ≤ k) ∧
      (∀ x y : Fin v, x ≠ y → ∃ i, x ∈ B i ∧ y ∈ B i) := by
  obtain ⟨a, rfl⟩ := h
  have hv : 81 * a = v := by omega
  let X := Σ j : Fin 21, Fin (copies j * a)
  have card : Fintype.card X = v := by
    simp only [X, Fintype.card_sigma, Fintype.card_fin, ← sum_mul, seed_size, hv]
  let e : X ≃ Fin v := Fintype.equivFinOfCardEq card
  let part (i : Fin 15) := (univ.filter fun j => i.val ∈ seed j).sigma
    (fun j => (univ : Finset (Fin (copies j * a))))
  let B (i : Fin 15) := (part i).map e.toEmbedding
  refine ⟨B, ?_, ?_⟩
  · intro i
    unfold B part
    rw [Finset.card_map, Finset.card_sigma]
    simp [← sum_mul, seed_load]
  · intro x y _
    obtain ⟨i, hx, hy⟩ := seed_meet (e.symm x).1 (e.symm y).1
    refine ⟨i, mem_map.mpr ⟨e.symm x, ?_, e.apply_symm_apply x⟩,
      mem_map.mpr ⟨e.symm y, ?_, e.apply_symm_apply y⟩⟩
    · exact Finset.mem_sigma.mpr ⟨mem_filter.mpr ⟨mem_univ _, hx⟩, mem_univ _⟩
    · exact Finset.mem_sigma.mpr ⟨mem_filter.mpr ⟨mem_univ _, hy⟩, mem_univ _⟩

#print axioms construct
end Stars15.Inverse
