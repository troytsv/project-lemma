module

public import Lemma039.RateOrdered
public import Lemma039.RaySelection

@[expose] public section

/-! Restrict the phase labels before applying the large-prime estimate.
All class choices are independent of the tolerance. -/
open LatinPhase LatinRectangle LatinBridge
noncomputable section
namespace LatinRay

/-- Only ordered witnesses for these actual subtypes are used. -/
def SubsetInput : Prop :=
  ∀ m : ℕ, ∀ [NeZero m], 2 ≤ m →
    ∀ S : Finset (H m), ∀ [Nonempty ↥S],
      B m < S.card → Stable Neg.neg S → OrderedInput ↥S m

theorem from_all
    (h : ∀ E : Type, ∀ [Fintype E] [Nonempty E] [DecidableEq E],
      ∀ m : ℕ, ∀ [NeZero m], 2 ≤ m → B m < Fintype.card E → OrderedInput E m) :
    SubsetInput := by
  intro m _ hm S _ hb _
  apply h ↥S m hm
  rwa [Fintype.card_coe]

/-- The phase of a class is its value. No copy tag, hence no collisions. -/
theorem subset_score {m : ℕ} [NeZero m] {S : Finset (H m)} [Nonempty ↥S]
    (hb : B m < S.card) (hs : Stable Neg.neg S) (ordered : OrderedInput ↥S m)
    (ε : ℝ) (he : 0 < ε) :
    ∃ P : ℕ, ∀ p : ℕ, P ≤ p → p.Prime →
      5 ≤ p ∧ ∃ R : Rectangle (B m * ((p-1)/2)) (S.card * ((p-1)/2)),
        LatinSelect.score R < ε := by
  have hcard : B m < Fintype.card ↥S := by rwa [Fintype.card_coe]
  obtain ⟨M,large⟩ := ordered_score hcard ordered (half_pos he)
  refine ⟨max M 5, fun p hp hpr => ?_⟩
  let : Fact p.Prime := ⟨hpr⟩
  have h5 : 5 ≤ p := by omega
  have ex := large p (by omega) h5 (within hs) (within_involution hs)
    (fun a => a.val) (fun _ => rfl)
  have free : LatinLaw.aliasPrice (fun a : ↥S => a.val) = 0 :=
    LatinLaw.no_alias Subtype.val_injective
  rw [Fintype.card_coe,free,zero_add] at ex
  obtain ⟨R,hR⟩ := ex
  exact ⟨h5,R,hR.trans_lt (half_lt_self he)⟩

/-- A single stable subset works before ε and before the prime threshold.
This also covers the entire phase space when C = m². -/
theorem class_score (ordered : SubsetInput) {m C : ℕ} [NeZero m]
    (hm : 2 ≤ m) (hb : B m < C) (hc : C ≤ m^2) :
    ∃ S : Finset (H m), S.card = C ∧ Stable Neg.neg S ∧
      ∀ ε : ℝ, 0 < ε → ∃ P : ℕ, ∀ p : ℕ, P ≤ p → p.Prime →
        5 ≤ p ∧ ∃ R : Rectangle (B m * ((p-1)/2)) (C * ((p-1)/2)),
          LatinSelect.score R < ε := by
  obtain ⟨S,rfl,hs⟩ := phase_subset m C hc
  let : Nonempty ↥S := by
    obtain ⟨a,ha⟩ := Finset.card_pos.mp ((Nat.zero_le (B m)).trans_lt hb)
    exact ⟨⟨a,ha⟩⟩
  exact ⟨S,rfl,hs,subset_score hb hs (ordered m hm S hb hs)⟩

end LatinRay
end
