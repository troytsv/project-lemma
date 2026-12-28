module

public import Lemma040.SLChoose
public import Lemma040.SLTransport
public import Lemma040.SLTable

@[expose] public section

namespace Capacity16.Pencil7
open Finset
set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 3000

variable {k v r : Nat} {A : Family} {w : Mask → Nat}

/-- Transport only the labels. We keep strict supersets of fours, all duplicate
    point IDs through the weights, and make no assertion on unused tests. -/
theorem normalize (h : Weighted k v A w)
    (sz : ∀ S ∈ A, 4 ≤ S.card) (g : Weighted.fours A = pencils7) :
    ∃ (r : Nat) (e : Equiv.Perm Nat),
      fixes e ∧ send e pencils7 = pencils7 ∧ send e tests = tests ∧
      (∀ S : Mask, pull e w (S.image e) = w S) ∧
      (∀ i : Nat, Weighted.load (send e A) (pull e w) (e i) = Weighted.load A w i) ∧
      Normal k v r (send e A) (pull e w) := by
  obtain ⟨a,ha,b,hb,c,hc,must,ok⟩ := choose h
  obtain ⟨j,e,hj,⟨fix,core,allTests⟩,allowedEq,requiredEq⟩ := orbit ha hb hc
  refine ⟨j,e,fix,core,allTests,pull_apply e w,load_send e A w,
    hj,reweight e fix h,permute_size e sz,?_,?_,?_⟩
  · rw [permute_fours,g,core]
  · intro T hT ht
    obtain ⟨S,hs,rfl⟩ := mem_image.mp hT
    rw [← allTests] at ht
    obtain ⟨U,hu,eq⟩ := mem_image.mp ht
    have us : U = S := image_injective e.injective eq
    subst U
    rw [← allowedEq]
    exact mem_image_of_mem (fun X : Mask => X.image e) (ok S hs hu)
  · rw [← requiredEq]
    exact image_subset_image must

/-- Interface for a proof that treats the normalized records uniformly. -/
theorem ready (h : Weighted k v A w) (sz : ∀ S ∈ A, 4 ≤ S.card)
    (g : Weighted.fours A = pencils7) :
    ∃ (r : Nat) (B : Family) (u : Mask → Nat), Normal k v r B u := by
  obtain ⟨j,e,_,_,_,_,_,b⟩ := normalize h sz g
  exact ⟨j,send e A,pull e w,b⟩

/-- On sixteen subsets of the original point set, use the actual preimage sizes. -/
theorem physical {B : Board v} (h : Cover k B) (two : 2 ≤ v)
    (sz : ∀ S ∈ Points.family B, 4 ≤ S.card)
    (g : Weighted.fours (Points.family B) = pencils7) :
    ∃ (r : Nat) (e : Equiv.Perm Nat),
      fixes e ∧ send e pencils7 = pencils7 ∧ send e tests = tests ∧
      (∀ S : Mask, pull e (Points.copies B) (S.image e) = Points.copies B S) ∧
      (∀ i : Nat, Weighted.load (send e (Points.family B)) (pull e (Points.copies B)) (e i) =
        Weighted.load (Points.family B) (Points.copies B) i) ∧
      Normal k v r (send e (Points.family B)) (pull e (Points.copies B)) :=
  normalize (Points.group h two) sz g

theorem Normal.four (d : Normal k v r A w) {F : Mask} (f : F ∈ pencils7) :
    F ∈ A ∧ F.card = 4 := by
  rw [← d.grid] at f
  exact mem_filter.mp f

theorem Normal.supersets (d : Normal k v r A w) {F : Mask} (f : F ∈ pencils7) :
    Weighted.supersetWeight A w F ≤ (4*k-v)/3 :=
  d.wt.supersets_le (d.four f).1 (d.four f).2

theorem Normal.positive (d : Normal k v r A w) {S : Mask} (s : S ∈ required r) :
    0 < w S := d.wt.pos _ (d.must s)

/-- Every actual mask either contains a priced four or is a legal residual
    candidate. This alternative does not assume any particular price table. -/
theorem Normal.candidate (d : Normal k v r A w) {S : Mask} (s : S ∈ A) :
    (∃ F ∈ pencils7, F ⊆ S) ∨
    (S ⊆ range 16 ∧ 5 ≤ S.card ∧
      (∀ F ∈ pencils7, (S ∩ F).Nonempty ∧ ¬ F ⊆ S) ∧
      (S ∈ tests → S ∈ allowed r) ∧
      ∀ T ∈ required r, (S ∩ T).Nonempty) := by
  by_cases f : ∃ F ∈ pencils7, F ⊆ S
  · exact .inl f
  right
  have ne : S.card ≠ 4 := by
    intro eq
    apply f
    refine ⟨S,?_,Subset.rfl⟩
    rw [← d.grid]
    exact mem_filter.mpr ⟨s,eq⟩
  have four := d.size _ s
  exact ⟨d.wt.sub _ s, by omega, fun F hF =>
    ⟨d.wt.meet _ s _ (d.four hF).1,fun sub => f ⟨F,hF,sub⟩⟩,
    d.tests_ok S s, fun T hT => d.wt.meet _ s T (d.must hT)⟩

end Capacity16.Pencil7
