module

public import Lemma040.HSSix
public import Lemma040.HSNormalize
public import Lemma040.HSTransport

@[expose] public section

namespace Heavy16
open Finset
set_option autoImplicit false

/-- One sparse choice, the original full family and every tie resolution.
The bound on the number of positive masks refers only to the new weighting. -/
theorem select_six (A : Family) (w : Weight)
    (sub : ∀ S ∈ A, S ⊆ range 16)
    (meet : ∀ S ∈ A, ∀ T ∈ A, (S ∩ T).Nonempty)
    (wn : ∀ S ∈ A, 0 ≤ w S)
    (cap : ∀ i ∈ range 16, (∑ S ∈ A, if i ∈ S then w S else 0) ≤ 1)
    (mass : 41 ≤ 12 * (∑ S ∈ A, w S)) :
    ∃ v, Scaled A w v ∧ Bounds A v ∧ (∃ F x, Top A v F x) ∧
      ∀ F x, Top A v F x → Selected A v F x := by
  obtain ⟨v,vn,vc,total,z,s⟩ := normalize A w sub meet wn cap mass
  have h : Scaled A w v := ⟨sub,meet,vn,vc,total,z,s⟩
  have b := bounds h
  exact ⟨v,h,b,exists_top b,fun _ _ p => any_top h p⟩

end Heavy16
