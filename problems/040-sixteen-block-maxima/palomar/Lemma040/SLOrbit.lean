module

public import Lemma040.SLData

@[expose] public section

namespace Capacity16.Pencil7
open Finset
set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 3000

/-- Read the image of one old coordinate. No action outside labels 0 through 15. -/
def act (x i : Nat) : Nat :=
  if i < 16 then (x >>> (4*i)) % 16 else i

/-- The two words are checked in both orders on the original labels.
    The set equalities concern actual incidence sets. -/
def Valid (p q : Nat) : Prop :=
  (∀ i ∈ range 16, act q (act p i) = i ∧ act p (act q i) = i) ∧
    send (act p) pencils7 = pencils7 ∧ send (act p) tests = tests

instance (p q : Nat) : Decidable (Valid p q) := by unfold Valid; infer_instance

def Motion (e : Equiv.Perm Nat) : Prop :=
  fixes e ∧ send e pencils7 = pencils7 ∧ send e tests = tests

theorem ofValid {p q : Nat} (h : Valid p q) :
    ∃ e : Equiv.Perm Nat, Motion e ∧ (e : Nat → Nat) = act p := by
  have tail (x i : Nat) (f : ¬ i < 16) : act x i = i := by
    simp only [act, ite_eq_right f]
  have round (i : Nat) : act q (act p i) = i ∧ act p (act q i) = i := by
    by_cases m : i < 16
    · exact h.1 i (mem_range.mpr m)
    · rw [tail p i m, tail q i m, tail p i m]
      exact ⟨rfl,rfl⟩
  let e : Equiv.Perm Nat :=
    ⟨act p, act q, fun i => (round i).1, fun i => (round i).2⟩
  exact ⟨e, ⟨fun i hi => tail p i (Nat.not_lt.mpr hi), h.2⟩, rfl⟩

abbrev Cert := Nat × Nat × Nat

def Good (x : Profile) (z : Cert) : Prop :=
  z.1 < 16 ∧ Valid z.2.1 z.2.2 ∧
    send (act z.2.1) (upper x) = allowed z.1 ∧
    send (act z.2.1) (lower x) = required z.1

instance (x : Profile) (z : Cert) : Decidable (Good x z) := by unfold Good; infer_instance

def cell (ws : List Cert) (b c : Nat) : Cert := ws[6*b+c]?.getD (16,0,0)

def Maps (x : Profile) : Prop :=
  ∃ (r : Nat) (e : Equiv.Perm Nat), r < 16 ∧ Motion e ∧
    send e (upper x) = allowed r ∧ send e (lower x) = required r

theorem Good.maps {x : Profile} {z : Cert} (h : Good x z) : Maps x := by
  obtain ⟨e, m, eq⟩ := ofValid h.2.1
  exact ⟨z.1, e, h.1, m, by rw [eq]; exact h.2.2⟩

end Capacity16.Pencil7
