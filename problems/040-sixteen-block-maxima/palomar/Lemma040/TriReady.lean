module

public import Lemma040.SLResult
public import Lemma040.TriChoice

@[expose] public section

namespace Capacity16.Pencil7
open Finset
set_option autoImplicit false

variable {k v : Nat} {A : Family} {w : Mask → Nat}

/-- A second relabeling at record 0. It preserves the entire allowed set,
    even if the actual rows occupy just part of it. -/
theorem triangle_motion (d : Normal k v 0 A w) :
    ∃ e : Equiv.Perm Nat,
      fixes e ∧ send e pencils7 = pencils7 ∧ send e tests = tests ∧
      send e (allowed 0) = allowed 0 ∧
      (∀ S : Mask, pull e w (S.image e) = w S) ∧
      (∀ i : Nat, Weighted.load (send e A) (pull e w) (e i) = Weighted.load A w i) ∧
      Normal k v 0 (send e A) (pull e w) ∧ Branch.Triangle (send e A) := by
  obtain ⟨e,⟨⟨fix,core,domain⟩,allowed_eq⟩,hits⟩ := Tri.complete A
  refine ⟨e,fix,core,domain,allowed_eq,pull_apply e w,load_send e A w,
    ⟨d.idx,reweight e fix d.wt,permute_size e d.size,?_,?_,?_⟩,hits⟩
  · rw [permute_fours,d.grid,core]
  · intro T hT ht
    obtain ⟨S,hs,rfl⟩ := mem_image.mp hT
    have old : S ∈ tests :=
      (Tri.corresponding (A := tests) (S := S) (e := e) rfl).mp (by rw [domain]; exact ht)
    rw [← allowed_eq]
    exact mem_image_of_mem (fun X : Mask => X.image e) (d.tests_ok _ hs old)
  · have h : required 0 = ∅ := by decide
    rw [h]
    exact empty_subset _

private theorem pull_comp (e f : Equiv.Perm Nat) (w : Mask → Nat) :
    pull (e.trans f) w = pull f (pull e w) := by
  funext S
  change w (S.image (e.trans f).symm) = w ((S.image f.symm).image e.symm)
  rw [image_image]
  rfl

/-- One permutation on the original family. Outside record 0 the original
    output of normalize is used as is. -/
theorem triangle_normalize (h : Weighted k v A w)
    (sz : ∀ S ∈ A, 4 ≤ S.card) (g : Weighted.fours A = pencils7) :
    ∃ (r : Nat) (e : Equiv.Perm Nat),
      fixes e ∧ send e pencils7 = pencils7 ∧ send e tests = tests ∧
      (∀ S : Mask, pull e w (S.image e) = w S) ∧
      (∀ i : Nat, Weighted.load (send e A) (pull e w) (e i) = Weighted.load A w i) ∧
      Normal k v r (send e A) (pull e w) ∧ (r = 0 → Branch.Triangle (send e A)) := by
  obtain ⟨r,e,fix,core,domain,mult,loads,n⟩ := normalize h sz g
  by_cases hr : r = 0
  · subst r
    obtain ⟨f,fix',core',domain',_,_,_,n',test'⟩ := triangle_motion n
    have m : Motion e := ⟨fix,core,domain⟩
    have p : Motion f := ⟨fix',core',domain'⟩
    obtain ⟨mf,mc,md⟩ := m.trans p
    refine ⟨0,e.trans f,mf,mc,md,pull_apply _ _,load_send _ _ _,?_,fun _ => ?_⟩
    · rw [send_comp,pull_comp]
      exact n'
    · rw [send_comp]
      exact test'
  · exact ⟨r,e,fix,core,domain,mult,loads,n,fun eq => (hr eq).elim⟩

/-- Feed both premises to the price theorem on one and the same family. -/
theorem triangle_ready (h : Weighted k v A w) (sz : ∀ S ∈ A, 4 ≤ S.card)
    (g : Weighted.fours A = pencils7) :
    ∃ (r : Nat) (B : Family) (u : Mask → Nat), Normal k v r B u ∧
      (r = 0 → Branch.Triangle B) := by
  obtain ⟨r,e,_,_,_,_,_,n,t⟩ := triangle_normalize h sz g
  exact ⟨r,send e A,pull e w,n,t⟩

/-- Multiplicities are the actual numbers of point IDs with each membership mask. -/
theorem triangle_physical {B : Board v} (h : Cover k B) (two : 2 ≤ v)
    (sz : ∀ S ∈ Points.family B, 4 ≤ S.card)
    (g : Weighted.fours (Points.family B) = pencils7) :
    ∃ (r : Nat) (e : Equiv.Perm Nat),
      fixes e ∧ send e pencils7 = pencils7 ∧ send e tests = tests ∧
      (∀ S : Mask, pull e (Points.copies B) (S.image e) = Points.copies B S) ∧
      (∀ i : Nat, Weighted.load (send e (Points.family B)) (pull e (Points.copies B)) (e i) =
        Weighted.load (Points.family B) (Points.copies B) i) ∧
      Normal k v r (send e (Points.family B)) (pull e (Points.copies B)) ∧
      (r = 0 → Branch.Triangle (send e (Points.family B))) :=
  triangle_normalize (Points.group h two) sz g

end Capacity16.Pencil7
