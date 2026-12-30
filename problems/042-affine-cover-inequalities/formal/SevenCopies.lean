import SevenBase

namespace CriticalJoin.Uniform
open Finset Seven
set_option autoImplicit false

/-- Replace every vertex by c twins, retaining all seven edge labels.
The construction is the complemented Fano example of Henning and Yeo. -/
theorem sharp_transversal (k : ℕ) (hk : 1 ≤ k) (h4 : 4 ∣ k) :
    ∃ (V : Finset (Fin 7 × ℕ)) (A : Fin 7 → Finset (Fin 7 × ℕ)),
      Function.Injective A ∧ 4 * V.card = 7 * k ∧
      (∀ i, A i ⊆ V ∧ (A i).card = k) ∧
      (∀ p ∈ V, (univ.filter fun i => p ∈ A i).card = 4) ∧
      ∃ S ⊆ V, S.card = 3 ∧ (∀ i, ∃ p ∈ S, p ∈ A i) ∧
        (∀ T ⊆ V, (∀ i, ∃ p ∈ T, p ∈ A i) → S.card ≤ T.card) ∧
        21 * k * S.card = 20 * V.card + 4 * k * 7 ∧
        7 * k * S.card = 12 * V.card := by
  obtain ⟨c, rfl⟩ := h4
  have first : 0 ∈ range c := mem_range.mpr (by omega)
  let V := (univ : Finset (Fin 7)) ×ˢ range c
  let A := fun i : Fin 7 => row i ×ˢ range c
  let S := ({0,1,3} : Finset (Fin 7)) ×ˢ ({0} : Finset ℕ)
  have vc : V.card = 7 * c := by
    unfold V
    rw [card_product, card_univ, Fintype.card_fin, card_range]
  have sc : S.card = 3 := by
    unfold S
    rw [card_product, card_singleton, mul_one]
    decide
  refine ⟨V, A, ?_, ?_, ?_, ?_, S, ?_, sc, ?_, ?_, ?_, ?_⟩
  · intro i j e
    rcases different i j with eq | ⟨p, pi, pj⟩
    · exact eq
    · have mem : (p,0) ∈ A i := mem_product.mpr ⟨pi,first⟩
      rw [e] at mem
      exact False.elim (pj (mem_product.mp mem).1)
  · rw [vc]
    omega
  · intro i
    refine ⟨fun p hp => mem_product.mpr ⟨mem_univ _, (mem_product.mp hp).2⟩, ?_⟩
    unfold A
    rw [card_product, Seven.size, card_range]
  · intro p hp
    have cp : p.2 ∈ range c := (mem_product.mp hp).2
    have eq : (univ.filter fun i => p ∈ A i) = row p.1 := by
      ext i
      simp only [A, mem_filter, mem_univ, true_and, mem_product, cp, and_true]
      exact symmetric p.1 i
    rw [eq, Seven.size]
  · intro p hp
    have zero : p.2 = 0 := mem_singleton.mp (mem_product.mp hp).2
    exact mem_product.mpr ⟨mem_univ _, zero.symm ▸ first⟩
  · intro i
    obtain ⟨p, hp, ip⟩ := three i
    exact ⟨(p,0), mem_product.mpr ⟨hp, mem_singleton_self _⟩, mem_product.mpr ⟨ip, first⟩⟩
  · intro T _ hits
    rw [sc]
    apply need_three Prod.fst
    intro i
    obtain ⟨p, hp, ip⟩ := hits i
    exact ⟨p, hp, (mem_product.mp ip).1⟩
  · rw [vc, sc]
    omega
  · rw [vc, sc]
    omega

end CriticalJoin.Uniform
