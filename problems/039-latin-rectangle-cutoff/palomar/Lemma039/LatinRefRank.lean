module

public import Lemma039.Credit

@[expose] public section

open LatinPhase Finset

namespace LatinRef

/-- A strictly order-respecting permutation assigns each label a zero-based
rank in its tie block, with no restriction on how ties are broken. -/
theorem rank_bounds {U : Type*} {n : ℕ} (S : Finset U) (f : U → ℝ)
    (e : Fin n ≃ ↥S) (P : Equiv.Perm (Fin n))
    (sorted : ∀ i j, f (e i).val < f (e j).val → P i < P j) (x : Fin n) :
    priorCount S f (e x).val ≤ (P x).val ∧
      (P x).val < priorCount S f (e x).val + tieCount S f (e x).val := by
  classical
  let L := S.filter (fun y => f y < f (e x).val)
  let T := S.filter (fun y => f y = f (e x).val)
  change L.card ≤ (P x).val ∧ (P x).val < L.card + T.card
  constructor
  · let embed : ↥L → ↥S := fun y => ⟨y.val, (mem_filter.mp y.property).1⟩
    have before (y : ↥L) : P (e.symm (embed y)) < P x := by
      apply sorted
      rw [e.apply_symm_apply]
      exact (mem_filter.mp y.property).2
    let pos : ↥L → Fin (P x).val := fun y => ⟨(P (e.symm (embed y))).val, before y⟩
    have hinj : Function.Injective pos := by
      intro y z h
      have valEq := congrArg Fin.val h
      have heq : P (e.symm (embed y)) = P (e.symm (embed z)) :=
        Fin.ext valEq
      have valEq' := congrArg Subtype.val (e.symm.injective (P.injective heq))
      exact Subtype.ext valEq'
    simpa only [Fintype.card_coe, Fintype.card_fin] using Fintype.card_le_of_injective pos hinj
  · let incl : Fin ((P x).val + 1) → Fin n :=
      fun j => ⟨j.val, lt_of_lt_of_le j.isLt (Nat.succ_le_of_lt (P x).isLt)⟩
    have through (j : Fin ((P x).val + 1)) :
        (e (P.symm (incl j))).val ∈ L ∪ T := by
      have hle : incl j ≤ P x := Nat.le_of_lt_succ j.isLt
      have hf : f (e (P.symm (incl j))).val ≤ f (e x).val := by
        apply le_of_not_gt
        intro h
        have hlt := sorted x (P.symm (incl j)) h
        rw [P.apply_symm_apply] at hlt
        exact (not_lt_of_ge hle) hlt
      have hm := (e (P.symm (incl j))).property
      rcases hf.lt_or_eq with h | h
      · exact mem_union.mpr (Or.inl (mem_filter.mpr ⟨hm, h⟩))
      · exact mem_union.mpr (Or.inr (mem_filter.mpr ⟨hm, h⟩))
    let label : Fin ((P x).val + 1) → ↥(L ∪ T) :=
      fun j => ⟨(e (P.symm (incl j))).val, through j⟩
    have hinj : Function.Injective label := by
      intro i j h
      have valEq := congrArg Subtype.val h
      have heq : e (P.symm (incl i)) = e (P.symm (incl j)) :=
        Subtype.ext valEq
      have valEq' := congrArg Fin.val (P.symm.injective (e.injective heq))
      exact Fin.ext valEq'
    have hcard : (P x).val + 1 ≤ (L ∪ T).card := by
      simpa only [Fintype.card_coe, Fintype.card_fin] using
        Fintype.card_le_of_injective label hinj
    exact Nat.lt_of_succ_le (hcard.trans (card_union_le L T))

end LatinRef
