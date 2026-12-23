module

public import Lemma028.SevenPhysical
public import Lemma028.SevenMass
public import Lemma028.SevenExamples

@[expose] public section

/-! Optimal deletion thresholds, the two minimum families and the unique
exception to a seven-value loss. All erasures are of the original set. -/
namespace Seven
open Finset Reflection019
variable {A : Finset ℤ}

theorem model_score {B : Finset ℤ} (h : HasAffineShape A B) : score A=score B := by
  obtain ⟨t,d,hd,rfl⟩ := h
  exact score_image _ _ hd

theorem inverse (n : A.card=7) (ap : ProgressionFree A) (hs : score A ≤ 33) :
    (HasAffineShape A P ∧ score A=33 ∧ Best A 27) ∨
    (HasAffineShape A Q ∧ score A=33 ∧ Best A 26) := by
  by_cases hp : HasAffineShape A P
  · exact Or.inl ⟨hp,(model_score hp).trans P_value.1,best_image hp P_value.2⟩
  have hq : HasAffineShape A Q := by
    by_contra hq
    exact physical ⟨n,ap,by omega,hp,Or.inl ⟨hs,hq⟩⟩
  exact Or.inr ⟨hq,(model_score hq).trans Q_value.1,best_image hq Q_value.2⟩

theorem minimum (A : Finset ℤ) (n : A.card=7)
    (ap : ∀ a ∈ A, ∀ b ∈ A, ∀ c ∈ A, a+c=2*b → a=b) :
    33 ≤ ((A ×ˢ A).image fun p => 2*p.1-p.2).card ∧
    (((A ×ˢ A).image fun p => 2*p.1-p.2).card = 33 ↔
      ∃ t d : ℤ, d ≠ 0 ∧
        (A=({0,1,3,4,9,10,12} : Finset ℤ).image (fun z => t+d*z) ∨
         A=({0,1,3,7,9,10,12} : Finset ℤ).image (fun z => t+d*z))) := by
  change 33 ≤ score A ∧ (score A=33 ↔ ∃ t d : ℤ, d ≠ 0 ∧
    (A=P.image (affine t d) ∨ A=Q.image (affine t d)))
  refine ⟨?_,?_,?_⟩
  · by_contra! h
    rcases inverse n ap h.le with h|h <;> omega
  · intro h
    rcases inverse n ap h.le with ⟨⟨t,d,hd,hp⟩,_⟩|⟨⟨t,d,hd,hq⟩,_⟩
    · exact ⟨t,d,hd,Or.inl hp⟩
    · exact ⟨t,d,hd,Or.inr hq⟩
  · rintro ⟨t,d,hd,h|h⟩
    · exact (model_score (B:=P) ⟨t,d,hd,h⟩).trans P_value.1
    · exact (model_score (B:=Q) ⟨t,d,hd,h⟩).trans Q_value.1

theorem separate_families (p : HasAffineShape A P) (q : HasAffineShape A Q) : False := by
  obtain ⟨z,hz,he⟩ := (best_image q Q_value.2).2
  have := (best_image p P_value.2).1 z hz
  omega

theorem unique_exception (n : A.card=7) (ap : ProgressionFree A) :
    ¬ Drop A ↔ HasAffineShape A P := by
  constructor
  · intro no
    by_contra hp
    by_cases low : score A ≤ 36
    · exact physical ⟨n,ap,low,hp,Or.inr no⟩
    · exact no (SurviveSeven.high A n (show 37 ≤ score A by omega))
  · rintro hp ⟨z,hz,h⟩
    have hs := (model_score hp).trans P_value.1
    have le := (best_image hp P_value.2).1 z hz
    omega

theorem loss (A : Finset ℤ) (n : A.card=7)
    (ap : ∀ a ∈ A, ∀ b ∈ A, ∀ c ∈ A, a+c=2*b → a=b) :
    (∀ z ∈ A, ((A ×ˢ A).image fun p => 2*p.1-p.2).card <
        (((A.erase z) ×ˢ (A.erase z)).image fun p => 2*p.1-p.2).card + 7) ↔
      ∃ t d : ℤ, d ≠ 0 ∧ A=({0,1,3,4,9,10,12} : Finset ℤ).image (fun x => t+d*x) := by
  change (∀ z ∈ A, score A < score (A.erase z) + 7) ↔ HasAffineShape A P
  rw [← unique_exception n ap]
  unfold Drop
  push Not
  rfl

theorem guarantee (n : A.card=7) (ap : ProgressionFree A) :
    ∃ z ∈ A, score (A.erase z) ≤ max 27 (score A-7) := by
  by_cases h : Drop A
  · obtain ⟨i,hi,le⟩ := h
    exact ⟨i,hi,by omega⟩
  · obtain ⟨i,hi,eq⟩ := (best_image ((unique_exception n ap).mp h) P_value.2).2
    exact ⟨i,hi,by omega⟩

/-- The literal question, strengthened in both parameters through two separate
guarantees. Neither erasure is assumed to be an endpoint. -/
theorem deletion (A : Finset ℤ) (n : A.card=7)
    (ap : ∀ a ∈ A, ∀ b ∈ A, ∀ c ∈ A, a+c=2*b → a=b) :
    (((A ×ˢ A).image fun p => 2*p.1-p.2).card ≤ 34 →
      ∃ z ∈ A, (((A.erase z) ×ˢ (A.erase z)).image fun p => 2*p.1-p.2).card ≤ 27) ∧
    (((A ×ˢ A).image fun p => 2*p.1-p.2).card ≤ 35 →
      ∃ z ∈ A, (((A.erase z) ×ˢ (A.erase z)).image fun p => 2*p.1-p.2).card ≤ 28) := by
  obtain ⟨i,hi,le⟩ := guarantee n ap
  constructor <;> intro h
  · change score A ≤ 34 at h
    exact ⟨i,hi,show score (A.erase i) ≤ 27 by omega⟩
  · change score A ≤ 35 at h
    exact ⟨i,hi,show score (A.erase i) ≤ 28 by omega⟩

def Bound (m b : ℕ) : Prop := ∀ A : Finset ℤ, A.card=7 → ProgressionFree A →
  score A ≤ m → ∃ z ∈ A, score (A.erase z) ≤ b

theorem requires {m b s k : ℕ} {xs : List ℤ} {ds : List ℕ}
    (univ : Bound m b) (w : Profile xs s ds k) (le : s ≤ m) : k ≤ b := by
  obtain ⟨i,hi,e⟩ := univ _ w.1 w.2.1 (w.2.2.1.trans_le le)
  exact (w.2.2.2.2.1 i hi).trans e

theorem thresholds (m : ℕ) :
    (Bound m 27 ↔ m≤34) ∧ (Bound m 28 ↔ m≤35) := by
  refine ⟨⟨fun h => ?_,fun h A n ap e => (deletion A n ap).1 (e.trans h)⟩,
    ⟨fun h => ?_,fun h A n ap e => (deletion A n ap).2 (e.trans h)⟩⟩
  · by_contra! e
    have := requires h example35 e
    omega
  · by_contra! e
    have := requires h example36 e
    omega

theorem table (m b : ℕ) (lo : 33 ≤ m) (hi : m ≤ 36) :
    (∀ A : Finset ℤ, A.card=7 →
      (∀ a ∈ A, ∀ c ∈ A, ∀ d ∈ A, a+d=2*c → a=c) →
      ((A ×ˢ A).image fun p => 2*p.1-p.2).card ≤ m →
      ∃ z ∈ A, (((A.erase z) ×ˢ (A.erase z)).image fun p => 2*p.1-p.2).card ≤ b)
       ↔ max 27 (m-7) ≤ b := by
  change Bound m b ↔ _
  constructor
  · intro h
    have h1 := requires h exampleP lo
    by_cases m35 : 35≤m
    · have h2 := requires h example35 m35
      by_cases m36 : 36≤m
      · have := requires h example36 m36
        omega
      · omega
    · omega
  · intro hb A n ap hs
    obtain ⟨i,hi,le⟩ := guarantee n ap
    exact ⟨i,hi,by omega⟩

end Seven
