module

public import Lemma031.Patterns78

@[expose] public section

open Finset
namespace Stars15.Small

/-- Every point already lies in a block if there is another point.
    Thus any two different copies of one point are also covered. -/
theorem clone {m v k : ℕ} (r : ℕ) (hv : 2 ≤ v) (h : Fits m v k) :
    Fits m (v*r) (k*r) := by
  obtain ⟨B,sz,cover⟩ := h
  let e : (Fin v × Fin r) ≃ Fin (v*r) :=
    Fintype.equivFinOfCardEq (by simp)
  let D (i : Fin m) := ((B i) ×ˢ (univ : Finset (Fin r))).map e.toEmbedding
  refine ⟨D,?_,?_⟩
  · intro i
    unfold D
    rw [card_map,card_product,card_univ,Fintype.card_fin]
    exact Nat.mul_le_mul_right r (sz i)
  have meet (x y : Fin v) : ∃ i, x ∈ B i ∧ y ∈ B i := by
    by_cases same : x = y
    · subst y
      let z : Fin v := ⟨if x.val = 0 then 1 else 0, by split <;> omega⟩
      have diff : x ≠ z := by
        intro u
        have := congrArg Fin.val u
        dsimp [z] at this
        split at this <;> omega
      obtain ⟨i,hx,_⟩ := cover x z diff
      exact ⟨i,hx,hx⟩
    exact cover x y same
  intro x y _
  obtain ⟨i,hx,hy⟩ := meet (e.symm x).1 (e.symm y).1
  exact ⟨i,mem_map.mpr ⟨e.symm x,mem_product.mpr ⟨hx,mem_univ _⟩,e.apply_symm_apply x⟩,
           mem_map.mpr ⟨e.symm y,mem_product.mpr ⟨hy,mem_univ _⟩,e.apply_symm_apply y⟩⟩

theorem tiny {m v k : ℕ} (hk : k < 2) (h : Fits m v k) : v ≤ 1 := by
  by_contra! big
  obtain ⟨B,s,c⟩ := h
  let x : Fin v := ⟨0,by omega⟩
  let y : Fin v := ⟨1,by omega⟩
  have ne : x ≠ y := fun h => Nat.zero_ne_one (congrArg Fin.val h)
  obtain ⟨i,hx,hy⟩ := c x y ne
  have b := card_le_card (show ({x,y} : Finset (Fin v)) ⊆ B i from
    insert_subset hx (singleton_subset_iff.mpr hy))
  simp only [card_pair ne] at b
  exact hk.not_ge (b.trans (s i))

end Stars15.Small
