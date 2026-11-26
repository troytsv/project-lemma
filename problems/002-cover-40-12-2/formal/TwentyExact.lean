import RatioFamily
import LowSingleton

namespace CoverForty
open Finset Incidence

/-- Doubling retains each original row twice, including in undersized or repeated
blocks. Points with identical first projection also need a block containing them. -/
theorem twenty_double_with_twins (h : Feasible 20 6 15) :
    ∃ D : Blocks, (∀ i, (D i).card ≤ 12) ∧ L14.CoversPairs D ∧
      ∀ x : Point, ∃ y : Point, y ≠ x ∧ row D y = row D x := by
  obtain ⟨B,cap,cover⟩ := h
  let e : Fin 20 × Fin 2 ≃ Point := finProdFinEquiv
  let D : Blocks := fun i => ((B i) ×ˢ (univ : Finset (Fin 2))).map e.toEmbedding
  have mem (i : Block) (x : Point) : x ∈ D i ↔ (e.symm x).1 ∈ B i := by
    change x ∈ ((B i) ×ˢ univ).map e.toEmbedding ↔ _
    rw [Finset.mem_map_equiv]
    simp
  refine ⟨D,?_,?_,?_⟩
  · intro i
    have hi := cap i
    simp only [D,card_map,card_product,card_univ,Fintype.card_fin]
    omega
  · intro x y _
    by_cases eq : (e.symm x).1 = (e.symm y).1
    · let a := (e.symm x).1
      let b : Fin 20 := if a = 0 then 1 else 0
      have ne : a ≠ b := by by_cases h : a = 0 <;> simp [b,h]
      obtain ⟨i,through,_⟩ := cover a b ne
      refine ⟨i,(mem i x).mpr through,(mem i y).mpr ?_⟩
      rwa [← eq]
    · obtain ⟨i,hx,hy⟩ := cover _ _ eq
      exact ⟨i,(mem i x).mpr hx,(mem i y).mpr hy⟩
  · intro x
    let a := e.symm x
    let other : Fin 2 := if a.2 = 0 then 1 else 0
    have ne : other ≠ a.2 := by
      by_cases h : a.2 = 0
      · simp [other,h]
      · simpa [other,h] using Ne.symm h
    let y := e (a.1, other)
    have sy : e.symm y = (a.1,other) := e.symm_apply_apply _
    refine ⟨y,fun hy => ne (congrArg Prod.snd (sy.symm.trans (congrArg e.symm hy))),?_⟩
    ext i
    simp only [row,mem_filter,mem_univ,true_and,mem,sy,a]

theorem twenty_no_fifteen : ¬ Feasible 20 6 15 := by
  intro h
  obtain ⟨D,cap,cover,twins⟩ := twenty_double_with_twins h
  obtain ⟨x,_,unique⟩ := exists_singleton_low cap cover
  obtain ⟨y,ne,same⟩ := twins x
  exact ne (unique y same)

/-- The historical twenty-point value now has a kernel proof independent of
the still-provisional forty-point optimum. -/
theorem ratio_two_exact : coveringNumber 20 6 = 16 := by
  apply coveringNumber_eq_of_bounds (by decide) ratio_two_upper
  intro b hb
  have low := ratio_lower (n := 2) (by decide) hb
  by_contra! lt
  exact twenty_no_fifteen ((show b = 15 by omega) ▸ hb)

theorem all_scales_except_four (n : ℕ) (hn : 0 < n) (ne : n ≠ 4) :
    coveringNumber (10*n) (3*n) =
      if n = 1 then 17 else if n = 2 ∨ n = 4 then 16 else 15 := by
  by_cases one : n = 1
  · subst n; simpa using ratio_one_exact
  by_cases two : n = 2
  · subst n; simpa using ratio_two_exact
  simpa [one,two,ne] using ratio_fifteen_exact (n := n) (by omega)

#print axioms ratio_two_exact
#print axioms all_scales_except_four
#print axioms twenty_double_with_twins
end CoverForty
