module

public import Lemma040.RPHigh
public import Lemma040.RPLow
public import Lemma040.RPPick
public import Lemma040.HSMain

@[expose] public section

namespace Heavy16.Price
open Finset
set_option autoImplicit false

/-- A supplied covering of all relevant elevens forces the strict mass drop.
The covering itself is a hypothesis. -/
theorem drop {A J : Family} {v : Weight} (h : Physical A v) (done : Closed A v)
    (s : J ⊆ A) (n : J.card = 11) (four : ∀ S ∈ J, S.card = 4) :
    5 * (∑ S ∈ J, v S) < 246 := by
  by_contra he
  have j : Eleven A J v := ⟨s,n,four,le_of_not_gt he⟩
  obtain ⟨F,p,b,g,k,q⟩ := done J j
  exact high h j k q

theorem ten {A : Family} {w v : Weight} (h : Scaled A w v) (done : Closed A v) :
    t A v ≤ 10 := by
  by_contra hn
  obtain ⟨J,j⟩ := extract (bounds h) (show 11 ≤ t A v by omega)
  exact (not_lt_of_ge j.mass) (drop (physical h) done j.sub j.count j.four)

/-- A mass-independent certificate route for any supplied eleven.
The consumer must still verify the prices or otherwise discharge each case. -/
theorem from_tree {A : Family} {w v : Weight} (h : Scaled A w v)
    (tree : ∀ J : Family, J ⊆ A → J.card = 11 → (∀ S ∈ J, S.card = 4) →
      ∃ F p b g, Head J F v ∧ High A F v p b g) :
    (∀ J : Family, J ⊆ A → J.card = 11 → (∀ S ∈ J, S.card = 4) →
      5 * (∑ S ∈ J, v S) < 246) ∧ t A v ≤ 10 := by
  have hq : Closed A v := fun J j => tree J j.sub j.count j.four
  exact ⟨fun _ sub len size => drop (physical h) hq sub len size,ten h hq⟩

/-- Conditional join at the original capacity. Use the same sparse witness
and the same labelled family for the high and low implications. -/
theorem choose (A : Family) (w : Weight)
    (sub : ∀ S ∈ A, S ⊆ range 16)
    (meet : ∀ S ∈ A, ∀ T ∈ A, (S ∩ T).Nonempty)
    (wn : ∀ S ∈ A, 0 ≤ w S)
    (cap : ∀ i ∈ range 16, (∑ S ∈ A, if i ∈ S then w S else 0) ≤ 1)
    (mass : 41 ≤ 12 * (∑ S ∈ A, w S)) :
    ∃ v, Scaled A w v ∧ Bounds A v ∧ (Closed A v → t A v ≤ 10) ∧
      (∃ F x, Top A v F x) ∧
      ∀ F x, Top A v F x → Selected A v F x ∧ ∀ p d ell, ¬ Low A F v p d ell := by
  obtain ⟨v,h,hb,k,a⟩ := select_six A w sub meet wn cap mass
  exact ⟨v,h,hb,ten h,k,fun F x hk => ⟨a F x hk,fun _ _ _ => low h hk⟩⟩

end Heavy16.Price
