module

public import Lemma039.RateJoin
public import Lemma039.RateOrdered

@[expose] public section

/-! The sealed common law supplies one of the two finite inputs. Alternatively
the ordered input, specialized to a copy, suffices directly. -/
open Finset LatinPhase LatinCalibration LatinRectangle
noncomputable section
namespace LatinBridge

/-- Uses a single calibrated law for every pair in the field. -/
theorem actual_law : CommonLaw := by
  intro m _ _ S hs
  refine ⟨LatinLaw.bound (Copies S),LatinLaw.bound_ge _,5,fun p _ _ hp large => ?_⟩
  exact LatinLaw.estimates (copy_involution hs) hp large (forgetCopy S) (copy_phase hs)

theorem finite_join (array : OrderedArray) : LatinSelect.CopyRate ∧ LatinSelect.Estimate14 :=
  selection actual_law array

/-- Feed the actual price of a duplicate pair through the single-array
consumer. This route has no universal rational-law premise. -/
theorem via_ordered {m : ℕ} [NeZero m] (hm : 2 ≤ m) {S : Finset (H m)}
    (hs : Stable Neg.neg S) (incoming : OrderedInput (Copies S) m)
    {ε : ℝ} (he : 0 < ε) :
    ∃ P : ℕ, ∀ p : ℕ, P ≤ p → p.Prime → 5 ≤ p →
      ∃ R : Rectangle (B m*((p-1)/2)) ((m^2+S.card)*((p-1)/2)),
        LatinSelect.score R ≤ 2*(B m:ℝ)*S.card/(3*((m^2+S.card:ℕ):ℝ)^2) + ε := by
  have h : B m < Fintype.card (Copies S) := by
    rw [card_copies]
    exact lt_of_lt_of_le (LatinSelect.primitive_lt hm) (Nat.le_add_right _ _)
  obtain ⟨N,hN⟩ := ordered_score h incoming he
  refine ⟨N,fun p hP hp h5 => ?_⟩
  let : Fact p.Prime := ⟨hp⟩
  have a := hN p hP h5 _ (copy_involution hs) _ (copy_phase hs)
  rw [card_copies,LatinLaw.copy_price] at a
  rw [Nat.cast_add,Nat.cast_pow]
  exact a

/-- Only copy classes are needed, even for this route through the general raw bound. -/
theorem ordered_join
    (incoming : ∀ m : ℕ, ∀ [NeZero m], 2 ≤ m → ∀ S : Finset (H m),
      Stable Neg.neg S → OrderedInput (Copies S) m) :
    LatinSelect.CopyRate ∧ LatinSelect.Estimate14 := by
  suffices h : LatinSelect.CopyRate from ⟨h,LatinSelect.estimate_equiv.mpr h⟩
  intro m hm D hD ε he
  let : NeZero m := ⟨by omega⟩
  obtain ⟨S,rfl,hs⟩ := phase_subset m D hD
  obtain ⟨P,hP⟩ := via_ordered hm hs (incoming m hm S hs) he
  refine ⟨P,fun p hp hpr h5 => ?_⟩
  obtain ⟨R,hR⟩ := hP p hp hpr h5
  refine ⟨R,hR.trans (add_le_add_left ?_ ε)⟩
  apply div_le_div_of_nonneg_right _ (by positivity)
  gcongr
  norm_num

end LatinBridge
end
