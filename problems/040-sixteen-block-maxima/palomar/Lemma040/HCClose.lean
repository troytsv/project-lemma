module

public import Lemma040.HCFollow
public import Lemma040.HHBook
public import Lemma040.AHMain
public import Lemma040.RPLink

@[expose] public section

namespace Heavy16.Price
open Finset
set_option autoImplicit false

/-- Complete physical discharge of every prescribed heavy eleven. -/
theorem closed {A : Family} {w v : Weight} (h : Scaled A w v) : Closed A v := by
  intro J j
  obtain ⟨F,e,R,hd,_,mem,_,_,fx,link⟩ := head_row h j
  obtain ⟨G,p,b,g,_,k,q⟩ := pay_given h j hd fx link (Cov.HighSuffix.All.derive R mem)
  exact ⟨G,p,b,g,k,q⟩

/-- This strict inequality also includes eleven-sets containing zero weights. -/
theorem below_eleven {A J : Family} {w v : Weight} (h : Scaled A w v)
    (sub : J ⊆ A) (n : J.card = 11) (four : ∀ S ∈ J, S.card = 4) :
    5 * (∑ S ∈ J, v S) < 246 :=
  drop (physical h) (closed h) sub n four

theorem scaled_ten {A : Family} {w v : Weight} (h : Scaled A w v) : t A v ≤ 10 :=
  ten h (closed h)

/-- From the input weighting at unit capacity. The count refers to positive
    four-masks for the same sparse weighting v. The ambient family stays A. -/
theorem sparse_ten (A : Family) (w : Weight)
    (sub : ∀ S ∈ A, S ⊆ range 16)
    (meet : ∀ S ∈ A, ∀ T ∈ A, (S ∩ T).Nonempty)
    (wn : ∀ S ∈ A, 0 ≤ w S)
    (cap : ∀ i ∈ range 16, (∑ S ∈ A, if i ∈ S then w S else 0) ≤ 1)
    (mass : 41 ≤ 12 * (∑ S ∈ A, w S)) :
    ∃ v, Scaled A w v ∧ t A v ≤ 10 := by
  obtain ⟨v,h,_⟩ := select_six A w sub meet wn cap mass
  exact ⟨v,h,scaled_ten h⟩

end Heavy16.Price
