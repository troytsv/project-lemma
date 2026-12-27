module

public import Lemma036.Travel
public import Lemma036.LatinSpec

@[expose] public section

open Finset
namespace LatinGrid
variable {k n : ℕ}

/-- A column within 2k of the one being repaired, available simultaneously
    for both incoming symbols, checked against every row. -/
theorem spare (P : Layout k n) (hkn : 4*k+2 ≤ n) (i : Fin k) (x : Fin n) :
    ∃ y : Fin n, |((P i y).val:ℚ) - (P i x).val| ≤ 2*k ∧
    (∀ j, P i y ≠ P j x) ∧ (∀ j, P i x ≠ P j y) := by
  let z := P i x
  let window (t : Fin (2*k+1)) : Fin n :=
    ⟨if z.val + 2*k < n then z.val + t.val else z.val - t.val,by split <;> omega⟩
  have inj : Function.Injective window := by
    intro t u hu
    have eq := congrArg Fin.val hu
    dsimp [window] at eq
    split at eq <;> omega
  let A := univ.image fun j => P j x
  let B := univ.image fun j => P i ((P j).symm z)
  have ha : #A ≤ k := card_image_le.trans_eq (by simp)
  have hb : #B ≤ k := card_image_le.trans_eq (by simp)
  have h : #(A ∪ B) < #(univ.image window) := by
    rw [card_image_of_injective _ inj, card_univ, Fintype.card_fin]
    have := card_union_le A B
    omega
  obtain ⟨w,hw,hfree⟩ := exists_mem_notMem_of_card_lt_card h
  obtain ⟨t,_,rfl⟩ := mem_image.mp hw
  refine ⟨(P i).symm (window t), ?_, ?_, ?_⟩
  · rw [Equiv.apply_symm_apply]
    change |((window t).val:ℚ) - z.val| ≤ _
    have up : (window t).val ≤ z.val + 2*k := by dsimp [window]; split <;> omega
    have dn : z.val ≤ (window t).val + 2*k := by dsimp [window]; split <;> omega
    have hu : ((window t).val:ℚ) ≤ z.val + 2*(k:ℚ) := by exact_mod_cast up
    have hd : (z.val:ℚ) ≤ (window t).val + 2*(k:ℚ) := by exact_mod_cast dn
    apply abs_le.mpr
    constructor <;> linarith only [hu,hd]
  · intro j he
    rw [Equiv.apply_symm_apply] at he
    exact hfree (mem_union_left B (mem_image.mpr ⟨j,mem_univ _,he.symm⟩))
  · intro j he
    apply hfree
    apply mem_union_right A
    refine mem_image.mpr ⟨j,mem_univ _,?_⟩
    dsimp [z]
    rw [he,Equiv.symm_apply_apply,Equiv.apply_symm_apply]

def exchange (P : Layout k n) (i : Fin k) (x y : Fin n) : Layout k n :=
  Function.update P i ((Equiv.swap x y).trans (P i))

theorem exchange_step (P : Layout k n) (i : Fin k) (x y : Fin n)
    (h : |((P i y).val:ℚ) - (P i x).val| ≤ 2*k) :
    totalStep P (exchange P i x y) ≤ 4*k := by
  unfold totalStep
  rw [sum_eq_single_of_mem i (mem_univ _)]
  · calc
      _ ≤ ∑ t, ((if t = x then (2:ℚ)*k else 0) + (if t = y then (2:ℚ)*k else 0)) := by
        apply sum_le_sum
        intro t _
        simp only [exchange,Function.update_self,Equiv.trans_apply,Equiv.swap_apply_def]
        split_ifs <;> subst_vars
        all_goals simp only [sub_self,abs_zero,add_zero,zero_add]
        all_goals first | positivity | exact h | rw [abs_sub_comm]; exact h
      _ = _ := by simp [sum_add_distrib]; ring
  · intro j _ hji
    simp [exchange, Function.update_of_ne hji]

end LatinGrid
