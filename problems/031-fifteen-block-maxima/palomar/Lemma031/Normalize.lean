module

public import Lemma031.Scored78
public import Lemma031.NoEight
public import Lemma031.Price78

@[expose] public section

open Finset
namespace Stars15.Envelope.Boundary
open Stars15.Inverse

open Stars15.Scored

theorem simplify78 (s : Family) (w : Edge → ℝ)
    (hi : ∀ p ∈ s, ∀ q ∈ s, (p ∩ q).Nonempty)
    (hw : ∀ p ∈ s, 0 < w p) (hm : 261 ≤ ∑ p ∈ s, w p) (hc : ∀ i, load s w i ≤ 78) :
    ∃ (t : Family) (a : Edge → ℝ), t ⊆ s ∧ t.card ≤ 15 ∧
      (∀ p ∈ t, 0 < a p) ∧ (∑ p ∈ s, w p) ≤ (∑ p ∈ t, a p) ∧
      (∀ i, load t a i ≤ 78) ∧ (t.card = 15 → ∀ i, load t a i = 78) := by
  have eq (t : Family) (a : Edge → ℝ) (x : Site) : load t a x = spot t a x := by
    simp only [load,star,spot,sum_filter]
  obtain ⟨t,v,sub,size,pv,more,cap,tight⟩ :=
    tight_sparse (C:=78) s w hi hw (by linarith) (fun i => (eq s w i).ge.trans (hc i))
  exact ⟨t,v,sub,size,pv,more,fun i => (eq t v i).le.trans (cap i),
    fun h i => (eq t v i).trans (tight h i)⟩

def Valid (s : Family) : Prop :=
  ∀ F : Family, F ⊆ s → (∀ p ∈ F, p.card = 4) →
    (∀ p ∈ F, ∀ q ∈ F, p ≠ q → (p ∩ q).card = 1) →
    F.card ≠ 9 ∧ (F.card = 8 → ¬∀ i, deg F i ≤ 3)

structure Reduced (s : Family) (w : Edge → ℝ) : Prop where
  hit : ∀ p ∈ s, ∀ q ∈ s, (p ∩ q).Nonempty
  pos : ∀ p ∈ s, 0 < w p
  cap : ∀ i, load s w i ≤ 78
  size : s.card ≤ 15
  tight : s.card = 15 → ∀ i, load s w i = 78
  low : 261 ≤ ∑ p ∈ s, w p

  valid : Valid s

def Eight (s : Family) : Prop :=
  ∃ F : Family, F ⊆ s ∧ F.card = 8 ∧ (∀ p ∈ F, p.card = 4) ∧
    (∀ p ∈ F, ∀ q ∈ F, p ≠ q → (p ∩ q).card = 1) ∧ (∀ x : Site, deg F x ≤ 3)

/-- Failing to find eight rows also precludes nine linear rows in this
    family. This deduction takes place before reducing the support. -/
theorem valid {s : Family} {w : Edge → ℝ}
    (hi : ∀ p ∈ s, ∀ q ∈ s, (p ∩ q).Nonempty)
    (nn : ∀ p ∈ s, 0 ≤ w p) (cap : ∀ i, load s w i ≤ 78)
    (mass : 261 ≤ ∑ p ∈ s, w p) (absent : ¬Eight s) :
    Valid s := by
  intro F sub four lin
  refine ⟨?_,fun e lim => absent ⟨F,sub,e,four,lin,lim⟩⟩
  intro nine
  have lim := rowDegrees hi nn cap (by norm_num) (by linarith) sub ⟨nine,four,lin⟩
  obtain ⟨A,a,c⟩ := exists_subset_card_eq (show 8 ≤ F.card by omega)
  refine absent ⟨A,a.trans sub,c,fun p hp => four p (a hp),
    fun p hp q hq => lin p (a hp) q (a hq),?_⟩
  intro x
  exact (card_le_card (show star A x ⊆ star F x from filter_subset_filter _ a)).trans (lim x)

end Stars15.Envelope.Boundary
