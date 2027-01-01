import TripleCollision

/-! Both height and phase separately index the independent checks. -/
namespace TriplePeriod
open Module

variable {n M : ℕ} [NeZero n]

theorem upper (p : Period n M) (U : Submodule Bit (Word n))
    (cov : Covers U) : n ≤ finrank Bit U + min M 3 := by
  classical
  let : Field Bit := Field.ofIsUnitOrEqZero (fun b => by
    rcases bit_cases b with rfl|rfl
    · exact Or.inr rfl
    · exact Or.inl isUnit_one)
  let W := U.dualAnnihilator
  let P := {z : Fin M × Fin 3 // ∃ f ∈ W, Head f z.1.val z.2.val}
  have small : Fintype.card P ≤ min M 3 := by
    have first : Function.Injective (fun z : P => z.val.1) := by
      intro a b e
      rcases a with ⟨⟨r,i⟩,f,hf,h⟩
      rcases b with ⟨⟨s,j⟩,g,hg,l⟩
      change r = s at e
      subst s
      have eq : i = j := Fin.ext (same_phase cov hf hg h l)
      subst j
      rfl
    have second : Function.Injective (fun z : P => z.val.2) := by
      intro a b e
      rcases a with ⟨⟨r,i⟩,f,hf,h⟩
      rcases b with ⟨⟨s,j⟩,g,hg,l⟩
      change i = j at e
      subst j
      have eq : r = s := by
        apply Fin.ext
        rcases lt_trichotomy r.val s.val with lt|eq|lt
        · exact (no_collision cov hg hf l h lt).elim
        · exact eq
        · exact (no_collision cov hf hg h l lt).elim
      subst s
      rfl
    apply le_min
    · simpa only [Fintype.card_fin] using Fintype.card_le_of_injective _ first
    · simpa only [Fintype.card_fin] using Fintype.card_le_of_injective _ second
  let e : W →ₗ[Bit] (P → Bit) := {
    toFun := fun f z => f.val (probe n z.val.1.val (z.val.2.val+1))
    map_add' := fun _ _ => rfl
    map_smul' := fun _ _ => rfl }
  have inject : Function.Injective e := by
    suffices trivialKer : ∀ f : W, e f = 0 → f = 0 by
      intro f g h
      exact sub_eq_zero.mp (trivialKer (f - g) (by
        funext z
        exact sub_eq_zero.mpr (congrFun h z)))
    intro f h
    by_contra hn
    have nz : f.val ≠ 0 := fun he => hn (Subtype.ext he)
    obtain ⟨r,i,lt,w⟩ := findHead p cov f.property nz
    let z : P := ⟨(⟨r,lt⟩, ⟨i,w.small⟩), f.val, f.property, w⟩
    have hv : f.val (probe n r (i+1)) = 0 := congrFun h z
    exact one_ne_zero (w.one.symm.trans hv)
  have dim : finrank Bit W ≤ min M 3 := by
    have hh := LinearMap.finrank_le_finrank_of_injective inject
    rw [finrank_pi] at hh
    exact hh.trans small
  have eq := Subspace.finrank_add_finrank_dualAnnihilator_eq U
  have amb : finrank Bit (Word n) = n := (finrank_pi Bit).trans (ZMod.card n)
  exact (eq.trans amb).symm.le.trans (Nat.add_le_add_left dim _)

end TriplePeriod
