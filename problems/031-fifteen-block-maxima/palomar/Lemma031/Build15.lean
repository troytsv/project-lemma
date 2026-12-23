module

public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Algebra.BigOperators.Fin
public import Lemma031.Round15
public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Data.Fintype.Sigma

@[expose] public section

open Finset
namespace Stars15.Inverse

/- Lines 0..2, 3..5, 6..8 and 9..11 form the four classes.
The last three groups use a full first class, a single second-class
line and site 12. They work because every ordinary quint omitting
12 uses the first or second class. -/
private def seed : Fin 18 → List ℕ := ![
  [0,3,6,9],[0,4,7,11],[0,5,8,10],
  [1,3,7,10],[1,4,8,9],[1,5,6,11],
  [2,3,8,11],[2,4,6,10],[2,5,7,9],
  [0,1,2,13,14],[3,4,5,13,14],[3,4,5,12,14],[3,4,5,12,13],
  [6,7,8,12,14],[9,10,11,12,13],
  [0,1,2,3,12],[0,1,2,4,12],[0,1,2,5,12]]

private def copies (p : Counts) : Fin 18 → ℕ := ![
  p.x,p.x,p.x,p.x,p.x,p.x,p.x,p.x,p.x,
  p.d-3*p.r,p.m,p.u,p.w,p.d,p.d,p.r,p.r,p.r]

set_option maxHeartbeats 2000000 in
private theorem seed_meet : ∀ j l : Fin 18, ∃ i : Fin 15,
    i.val ∈ seed j ∧ i.val ∈ seed l := by decide +kernel

private theorem seed_size {k : ℕ} (p : Counts) (g : Good p k) :
    ∑ j, copies p j = target k := by
  simp [Fin.sum_univ_succ,copies]
  unfold Good at g
  omega

set_option maxHeartbeats 4000000 in
private theorem seed_load {k : ℕ} (p : Counts) (g : Good p k) (i : Fin 15) :
    (∑ j ∈ univ.filter (fun j => i.val ∈ seed j), copies p j) ≤ k := by
  unfold Good at g
  rw [sum_filter]
  simp only [Fin.sum_univ_succ]
  fin_cases i <;> norm_num [seed,copies] <;> omega

theorem build (k : ℕ) (hk : 27 ≤ k) :
    ∃ B : Fin 15 → Finset (Fin (target k)), (∀ i, (B i).card ≤ k) ∧
      (∀ x y : Fin (target k), x ≠ y → ∃ i, x ∈ B i ∧ y ∈ B i) := by
  obtain ⟨⟨p,g⟩,_⟩ := target_spec k hk
  let v := target k
  let X := Σ j : Fin 18, Fin (copies p j)
  have card : Fintype.card X = v := by
    simp only [X, Fintype.card_sigma, Fintype.card_fin, seed_size p g, v]
  let e : X ≃ Fin v := Fintype.equivFinOfCardEq card
  let part (i : Fin 15) := (univ.filter fun j => i.val ∈ seed j).sigma
    (fun j => (univ : Finset (Fin (copies p j))))
  let B (i : Fin 15) := (part i).map e.toEmbedding
  refine ⟨B, ?_, ?_⟩
  · intro i
    unfold B part
    rw [Finset.card_map, Finset.card_sigma]
    simp only [card_univ,Fintype.card_fin]
    exact seed_load p g i
  · intro x y _
    obtain ⟨i, hx, hy⟩ := seed_meet (e.symm x).1 (e.symm y).1
    refine ⟨i, mem_map.mpr ⟨e.symm x, ?_, e.apply_symm_apply x⟩,
      mem_map.mpr ⟨e.symm y, ?_, e.apply_symm_apply y⟩⟩
    · exact Finset.mem_sigma.mpr ⟨mem_filter.mpr ⟨mem_univ _, hx⟩, mem_univ _⟩
    · exact Finset.mem_sigma.mpr ⟨mem_filter.mpr ⟨mem_univ _, hy⟩, mem_univ _⟩

end Stars15.Inverse
