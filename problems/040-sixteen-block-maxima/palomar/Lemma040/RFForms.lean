module

public import Lemma040.RFIndex
public import Lemma040.RFScale
public import Lemma040.LJAccess

@[expose] public section

namespace Heavy16.Certificate
open Finset Heavy Cov.PreJoin
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 4096

/-- Both encodings take bit i to label i. The exact list and label permutation
    supplied by the prefix work for the low certificate. -/
theorem reaches_book {F : Family} {v : Weight} {x : ℝ} {n : Nat} (test : Six F v x n) :
    Reaches (fun fs => fs ∈ Book.r6) F := by
  obtain ⟨fs,e,_,mem,_,_,_,_,_,fix,image,_⟩ := at_book test
  exact ⟨fs,e,mem,fix,image⟩

/-- All the fours of the original real family, including any zero weights. -/
theorem unit_of_suffixes (suf : Suffixes (fun fs => fs ∈ Book.r6))
    {A : Family} {w : Weight}
    (sub : ∀ S ∈ A, S ⊆ range 16)
    (meet : ∀ S ∈ A, ∀ T ∈ A, (S ∩ T).Nonempty)
    (wn : ∀ S ∈ A, 0 ≤ w S)
    (cap : ∀ i ∈ range 16, (∑ S ∈ A, if i ∈ S then w S else 0) ≤ 1)
    (mass : 41 ≤ 12 * (∑ S ∈ A, w S))
    (many : 7 ≤ (Global.fours A).card) :
    Forms A :=
  via_index (fun fs => fs ∈ Book.r6) sub meet wn cap mass many
    (fun _ h => Price.closed h) (fun _ _ _ _ test _ => reaches_book test) suf

/-- N is the integer population. The auxiliary real reweighting never
    replaces the ambient masks used in Forms. -/
theorem weighted_of_suffixes (suf : Suffixes (fun fs => fs ∈ Book.r6))
    {k N : Nat} {A : Family} {w : Mask → Nat} (h : Capacity16.Weighted k N A w)
    (hk : 0 < k) (mass : 41 * k ≤ 12 * N) (many : 7 ≤ (Global.fours A).card) :
    Forms A := by
  obtain ⟨pos,cap,_,iff⟩ := h.unit_data hk
  exact unit_of_suffixes suf (w := fun S => (w S : ℝ) / k) h.sub h.meet
    (fun S hs => (pos S hs).le) cap (iff.mpr mass) many

end Heavy16.Certificate
