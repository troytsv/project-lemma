module

public import Lemma028.FiveFinite
public import Lemma028.Deletion

@[expose] public section

namespace Reflection019.FiveLinear

open Finset

def pointRow : Fin 5 → Row := ![⟨0,0,0,0⟩, ⟨1,0,0,0⟩, ⟨1,1,0,0⟩,
  ⟨1,1,1,0⟩, ⟨1,1,1,1⟩]

def gaps (x : Fin 5 → ℚ) : Fin 4 → ℚ :=
  fun i => x i.succ - x i.castSucc

theorem gaps_positive {x : Fin 5 → ℚ} (hx : StrictMono x) : ∀ i, 0 < gaps x i := by
  intro i
  exact sub_pos.mpr (hx (by simp [Fin.lt_def]))

theorem pointRow_eval (x : Fin 5 → ℚ) (i : Fin 5) :
    (pointRow i).eval (gaps x) = x i - x 0 := by
  fin_cases i
  · change 0*(x 1-x 0) + 0*(x 2-x 1) + 0*(x 3-x 2) + 0*(x 4-x 3) = x 0 - x 0
    ring
  · change 1*(x 1-x 0) + 0*(x 2-x 1) + 0*(x 3-x 2) + 0*(x 4-x 3) = x 1 - x 0
    ring
  · change 1*(x 1-x 0) + 1*(x 2-x 1) + 0*(x 3-x 2) + 0*(x 4-x 3) = x 2 - x 0
    ring
  · change 1*(x 1-x 0) + 1*(x 2-x 1) + 1*(x 3-x 2) + 0*(x 4-x 3) = x 3 - x 0
    ring
  · change 1*(x 1-x 0) + 1*(x 2-x 1) + 1*(x 3-x 2) + 1*(x 4-x 3) = x 4 - x 0
    ring

theorem out_identity : ∀ i : Fin 20, (offLabel i).1 ≠ (offLabel i).2 ∧
    out i = ((pointRow (offLabel i).1).smul 2).sub (pointRow (offLabel i).2) := by
  decide +kernel

theorem ap_identity (r : Row) (hr : r ∈ apRows) : ∃ i j k : Fin 5,
    i < j ∧ j < k ∧ r = (((pointRow j).smul 2).sub (pointRow i)).sub (pointRow k) := by
  have h : apRows.all (fun r => decide (∃ i j k : Fin 5, i < j ∧ j < k ∧
      r = (((pointRow j).smul 2).sub (pointRow i)).sub (pointRow k))) = true := by
    decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp h _ hr)

theorem ap_eval_nonzero {B : Finset ℚ} {x : Fin 5 → ℚ}
    (hx : StrictMono x) (hin : ∀ i, x i ∈ B) (hf : ProgressionFree B)
    (r : Row) (hr : r ∈ apRows) : r.eval (gaps x) ≠ 0 := by
  obtain ⟨i,j,k,hij,_,rfl⟩ := ap_identity r hr
  intro he
  simp only [Row.eval_sub, Row.eval_smul, pointRow_eval] at he
  exact (hx hij).ne (hf _ (hin i) _ (hin j) _ (hin k) (by norm_num at he; linarith))

def values (g : Fin 4 → ℚ) : Finset ℚ := univ.image fun i : Fin 20 => (out i).eval g

theorem values_small {B : Finset ℚ} {x : Fin 5 → ℚ}
    (hc : B.card = 5) (hx : StrictMono x) (hin : ∀ i, x i ∈ B)
    (hf : ProgressionFree B) (h : (reflections B).card ≤ 21) :
    (values (gaps x)).card ≤ 16 := by
  let f := fun v : ℚ => v + x 0
  have inj : Function.Injective f := fun _ _ h => add_right_cancel h
  have sub : ((values (gaps x)).image f) ⊆ offReflections B := by
    intro z hz
    obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp hz
    unfold values at hv
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hv
    refine mem_offReflections.mpr ⟨_,hin (offLabel i).1,_,hin (offLabel i).2,
      hx.injective.ne (out_identity i).1,?_⟩
    unfold f
    rw [(out_identity i).2,Row.eval_sub,Row.eval_smul,pointRow_eval,pointRow_eval]
    push_cast
    ring
  have bound := Finset.card_le_card sub
  rw [Finset.card_image_of_injective _ inj] at bound
  rw [card_reflections_eq_card_add_offReflections hf,hc] at h
  omega

private theorem collision_lookup : ∀ i j : Fin 20, i < j →
    oneSign ((out i).sub (out j)) = true ∨
      ∃ k : Fin 45, collisionRow k = (out i).sub (out j) := by decide +kernel

theorem get_collision {g : Fin 4 → ℚ} (hg : ∀ i, 0 < g i) {i j : Fin 20}
    (hij : i < j) (he : (out i).eval g = (out j).eval g) :
    ∃ k : Fin 45, collisionRow k = (out i).sub (out j) := by
  rcases collision_lookup i j hij with h | h
  · exact False.elim (((out i).sub (out j)).oneSign_eval_ne_zero hg h (by simp [he]))
  · exact h

theorem collision_of_projection {β : Type*} [DecidableEq β] {g : Fin 4 → ℚ}
    (hv : (values g).card ≤ 16) (p : Fin 20 → β) (hp : 17 ≤ (univ.image p).card) :
    ∃ i j : Fin 20, i < j ∧ (out i).eval g = (out j).eval g ∧ p i ≠ p j := by
  classical
  by_contra! bad
  have hfactor (i j : Fin 20) (h : (out i).eval g = (out j).eval g) : p i = p j := by
    rcases lt_trichotomy i j with hij | rfl | hji
    · exact bad i j hij h
    · rfl
    · exact (bad j i hji h.symm).symm
  let v := fun i : Fin 20 => (out i).eval g
  have hrep (z : ℚ) : ∃ i : Fin 20, z ∈ values g → v i = z := by
    by_cases hz : z ∈ values g
    · obtain ⟨i,_,hi⟩ := mem_image.mp hz
      exact ⟨i, fun _ => hi⟩
    · exact ⟨0, fun h => (hz h).elim⟩
  choose rep hrepr using hrep
  have hsurj : Set.SurjOn (p ∘ rep) (↑(values g)) (↑(univ.image p)) := by
    intro a ha
    obtain ⟨i, _, hi⟩ := mem_image.mp ha
    have him : v i ∈ values g := mem_image_of_mem _ (mem_univ _)
    exact ⟨v i, him, (hfactor _ _ (hrepr _ him)).trans hi⟩
  have hle := card_le_card_of_surjOn (p ∘ rep) hsurj
  omega

end Reflection019.FiveLinear
