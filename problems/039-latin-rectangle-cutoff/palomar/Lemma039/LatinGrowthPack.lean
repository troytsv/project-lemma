module

public import Lemma039.LatinLawJoin

@[expose] public section

open Finset LatinPhase
noncomputable section
namespace LatinGrowth

/-- Distinct labels may carry the same phase. The involution acts on labels. -/
structure Pack (m C : ℕ) [NeZero m] where
  E : Type
  [finite : Fintype E]
  [ne : Nonempty E]
  [decEq : DecidableEq E]
  card : Fintype.card E = C
  τ : E → E
  z : E → H m
  inv : Function.Involutive τ
  neg : ∀ e, z (τ e) = -z e
  fibres : ∀ x : H m, (univ.filter (fun e : E => z e = x)).card ≤ 2
  price : LatinLaw.aliasPrice z =
    2 * (B m : ℝ) * ((C - m^2 : ℕ) : ℝ) / (3 * (C : ℝ)^2)

private theorem fibre_bound {E X : Type} [Fintype E] [DecidableEq X]
    (z : E → X) (tag : E → Bool)
    (joint : ∀ a b, z a = z b → tag a = tag b → a = b) (x : X) :
    (univ.filter (fun e : E => z e = x)).card ≤ 2 := by
  refine le_trans (b := (univ : Finset Bool).card) ?_ (by simp)
  apply card_le_card_of_injOn tag
  · exact fun _ _ => mem_univ _
  · intro a ha b hb h
    exact joint a b ((mem_filter.mp ha).2.trans (mem_filter.mp hb).2.symm) h

/-- Restrict the phase space up to capacity. Above capacity, retain a separate
    second label for each element of a negation-stable subset. -/
theorem pack (m C : ℕ) [NeZero m] (hc : 0 < C) (hd : C ≤ 2*m^2) :
    Nonempty (Pack m C) := by
  by_cases h : C ≤ m^2
  · obtain ⟨S,hs,st⟩ := phase_subset m C h
    have cnt : Fintype.card ↥S = C := (Fintype.card_coe S).trans hs
    have inj : Function.Injective (fun a : ↥S => a.val) := Subtype.val_injective
    refine ⟨{ E := ↥S
              finite := inferInstance
              ne := Fintype.card_pos_iff.mp (by rw [cnt]; exact hc)
              decEq := inferInstance
              card := cnt
              τ := within st
              z := fun a => a.val
              inv := within_involution st
              neg := fun _ => rfl
              fibres := fibre_bound (fun a : ↥S => a.val) (fun _ => false)
                (fun _ _ e _ => inj e)
              price := ?_ }⟩
    rw [LatinLaw.no_alias inj, Nat.sub_eq_zero_of_le h]
    simp
  · obtain ⟨S,hs,st⟩ := phase_subset m (C - m^2) (by omega)
    have sum : m^2 + S.card = C := by omega
    have den : (m : ℝ)^2 + (S.card : ℝ) = (C : ℝ) := by exact_mod_cast sum
    refine ⟨{ E := Copies S
              finite := inferInstance
              ne := ⟨Sum.inl 0⟩
              decEq := inferInstance
              card := (card_copies S).trans sum
              τ := copyNeg st
              z := forgetCopy S
              inv := copy_involution st
              neg := copy_phase st
              fibres := ?_
              price := ?_ }⟩
    · refine fibre_bound (forgetCopy S) (Sum.elim (fun _ => false) (fun _ => true)) ?_
      rintro (a|a) (b|b) hz ht
      · exact congrArg Sum.inl (show a = b from hz)
      · change false = true at ht
        cases ht
      · change true = false at ht
        cases ht
      · exact congrArg Sum.inr (show a = b from Subtype.ext hz)
    · rw [LatinLaw.copy_price,den,hs]

end LatinGrowth
end
