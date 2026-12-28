module

public import Lemma039.RateLimit

@[expose] public section

open Finset LatinPhase LatinCalibration
noncomputable section
namespace LatinBridge

def CommonLaw : Prop :=
  ∀ m : ℕ, ∀ [NeZero m], 2 ≤ m → ∀ S : Finset (H m),
    ∀ hs : Stable Neg.neg S, LawInput hs

def OrderedArray : Prop :=
  ∀ m : ℕ, ∀ [NeZero m], 2 ≤ m → ∀ S : Finset (H m),
    ∀ hs : Stable Neg.neg S, DrawInput hs

theorem supply (law : CommonLaw) (array : OrderedArray) : OneSet := by
  intro m _ hm D hD
  obtain ⟨S,hc,hs⟩ := phase_subset m D hD
  exact ⟨S,hc,hs,pair_inputs hs (law m hm S hs) (array m hm S hs)⟩

/-- Conditional transfer to the actual unordered score and the prime limsup. -/
theorem selection (law : CommonLaw) (array : OrderedArray) :
    LatinSelect.CopyRate ∧ LatinSelect.Estimate14 := by
  have h := copy_rate (supply law array)
  exact ⟨h,LatinSelect.estimate_equiv.mpr h⟩

end LatinBridge
end
