module

public import Lemma040.SLPaths
public import Lemma040.PTSpec

@[expose] public section

namespace Capacity16.Pencil7.Tri
open Finset
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 3000

/-- The three edges in the order used by the price certificate. -/
inductive Hue where
  | a | b | c
  deriving DecidableEq

open Hue

def number : Hue → Nat
  | a => 4
  | b => 2
  | c => 1

def mark (i : Nat) (x : Hue) : Mask := test i (number x)

def Stable (e : Equiv.Perm Nat) : Prop :=
  Motion e ∧ send e (allowed 0) = allowed 0

def Reaches (A : Family) : Prop :=
  ∃ e : Equiv.Perm Nat, Stable e ∧ Branch.Triangle (send e A)

theorem done_here {A : Family} (h : Branch.Triangle A) : Reaches A := by
  have identity (X : Family) : send (Equiv.refl Nat) X = X := by
    change X.image (fun Y : Mask => Y.image id) = X
    have pointwise : (fun Y : Mask => Y.image id) = id := by
      funext Y
      exact image_id
    rw [pointwise]
    exact image_id
  exact ⟨Equiv.refl Nat, ⟨Motion.refl, identity _⟩, by rw [identity]; exact h⟩

theorem before {A : Family} {e : Equiv.Perm Nat} (he : Stable e)
    (h : Reaches (send e A)) : Reaches A := by
  obtain ⟨f,hf,t⟩ := h
  refine ⟨e.trans f, ⟨he.1.trans hf.1, ?_⟩, ?_⟩
  · rw [send_comp,he.2,hf.2]
  · rw [send_comp]
    exact t

private theorem action (p : List Nat) (h : ∀ d ∈ p, d < 5)
    (s : follow p (code 0) = code 0) :
    ∃ e : Equiv.Perm Nat, Stable e ∧ (e : Nat → Nat) = travel p := by
  have ht : Short (code 0) := ⟨by decide,by decide,by decide⟩
  obtain ⟨e,he,path,perm,_⟩ := realize h ht
  rw [s] at perm
  exact ⟨e,⟨he,perm⟩,path⟩

/-- The shear sends classes 1,2,3 to 3,1,2 and leaves all colors alone. -/
theorem turn :
    ∃ e : Equiv.Perm Nat, Stable e ∧ ∀ x : Hue,
      (mark 0 x).image e = mark 0 x ∧ (mark 1 x).image e = mark 3 x ∧
      (mark 2 x).image e = mark 1 x ∧ (mark 3 x).image e = mark 2 x := by
  obtain ⟨e,he,path⟩ := action [1] (by decide) (by decide)
  refine ⟨e,he,?_⟩
  intro x
  rw [path]
  cases x <;> decide +kernel

def ab : Hue → Hue
  | a => b
  | b => a
  | c => c

def bc : Hue → Hue
  | a => a
  | b => c
  | c => b

def Recolor (f : Hue → Hue) : Prop :=
  ∃ e : Equiv.Perm Nat, Stable e ∧ ∀ x : Hue,
    (mark 0 x).image e = mark 0 (f x) ∧ (mark 1 x).image e = mark 1 (f x) ∧
    (mark 2 x).image e = mark 2 (f x) ∧ (mark 3 x).image e = mark 3 (f x)

/-- Swap labels 13 and 14. -/
theorem swap_ab : Recolor ab := by
  obtain ⟨e,he,path⟩ := action [3] (by decide) (by decide)
  refine ⟨e,he,?_⟩
  intro x
  rw [path]
  cases x <;> decide +kernel

/-- The composite swaps 12 and 13. Only the composite needs to fix the triangle. -/
theorem swap_bc : Recolor bc := by
  obtain ⟨e,he,path⟩ := action [2,4] (by decide) (by decide)
  refine ⟨e,he,?_⟩
  intro x
  rw [path]
  cases x <;> decide +kernel

theorem corresponding {A : Family} {S T : Mask} {e : Equiv.Perm Nat}
    (eq : S.image e = T) : T ∈ send e A ↔ S ∈ A := by
  subst T
  constructor
  · intro mem
    obtain ⟨U,hU,same⟩ := mem_image.mp mem
    exact (image_injective e.injective same : U = S) ▸ hU
  · exact fun s => mem_image_of_mem (fun U : Mask => U.image e) s

end Capacity16.Pencil7.Tri
