import Frame15

open Finset
namespace Stars15.Inverse

/-- At the exact ratio, one of the nine rank-four types has multiplicity
    5k/24. Repeated blocks and empty blocks are allowed in the input. -/
theorem integer_necessity (h : Rigidity) {v k : ℕ}
    (hv : 2 ≤ v) (hk : 0 < k) (hr : 8 * v = 27 * k)
    (B : Fin 15 → Finset (Fin v)) (cap : ∀ i, (B i).card ≤ k)
    (cover : ∀ x y : Fin v, x ≠ y → ∃ i, x ∈ B i ∧ y ∈ B i) : 24 ∣ k := by
  let P (x : Fin v) : Edge := univ.filter fun i => x ∈ B i
  let A := univ.image P
  let n (p : Edge) := (univ.filter fun x => P x = p).card
  have support (x : Fin v) : P x ∈ A := mem_image_of_mem P (mem_univ x)
  have common (x y : Fin v) : ∃ i, x ∈ B i ∧ y ∈ B i := by
    by_cases he : x = y
    · subst y
      let z : Fin v := ⟨if x.val = 0 then 1 else 0, by split <;> omega⟩
      have hxz : x ≠ z := by
        intro e
        have := congrArg Fin.val e
        dsimp [z] at this
        split at this <;> omega
      obtain ⟨i, hi, _⟩ := cover x z hxz
      exact ⟨i, hi, hi⟩
    · exact cover x y he
  have meet : ∀ p ∈ A, ∀ q ∈ A, (p ∩ q).Nonempty := by
    intro p hp q hq
    obtain ⟨x, _, rfl⟩ := mem_image.mp hp
    obtain ⟨y, _, rfl⟩ := mem_image.mp hq
    obtain ⟨i, hx, hy⟩ := common x y
    exact ⟨i, mem_inter.mpr ⟨by simp [P, hx], by simp [P, hy]⟩⟩
  have hk' : 0 < (k : ℝ) := by exact_mod_cast hk
  let w (p : Edge) : ℝ := 24 * (n p : ℝ) / k
  have positive : ∀ p ∈ A, 0 < w p := by
    intro p hp
    obtain ⟨x, _, rfl⟩ := mem_image.mp hp
    have hn : 0 < n (P x) := card_pos.mpr ⟨x, mem_filter.mpr ⟨mem_univ x, rfl⟩⟩
    unfold w
    positivity
  have count (T : Family) :
      (∑ p ∈ T, w p) = 24 * ((univ.filter fun x => P x ∈ T).card : ℝ) / k := by
    have hf : (∑ p ∈ T, n p) = (univ.filter fun x => P x ∈ T).card :=
      sum_card_fiberwise_eq_card_filter univ T P
    simp only [w, ← sum_div, ← mul_sum, ← Nat.cast_sum, hf]
  have mass : 81 ≤ ∑ p ∈ A, w p := by
    rw [count, le_div_iff₀ hk']
    simp only [support, filter_true, card_univ, Fintype.card_fin]
    have hr' : 8 * (v : ℝ) = 27 * (k : ℝ) := by exact_mod_cast hr
    linarith
  have loads : ∀ i, load A w i ≤ 24 := by
    intro i
    have same : (univ.filter fun x => P x ∈ star A i) = B i := by
      ext x
      simp only [star, mem_filter, mem_univ, support, true_and]
      simp [P]
    rw [load, count, same, div_le_iff₀ hk']
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast cap i) (by norm_num)
  let z : Model := ⟨A, w, meet, fun p hp => (positive p hp).le, mass, loads⟩
  have frame : Frame z := h z positive
  obtain ⟨p, hp⟩ := card_pos.mp (show 0 < z.F.card by rw [frame.nine]; decide)
  have hw : 24 * (n p : ℝ) / k = 5 := frame.five p hp
  have eq : 24 * n p = 5 * k := by exact_mod_cast (div_eq_iff hk'.ne').mp hw
  omega

#print axioms integer_necessity
end Stars15.Inverse
