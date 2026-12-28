module

public import Lemma040.Bridge

@[expose] public section

namespace Heavy.Global
open Column Finset
set_option autoImplicit false

abbrev Family := Finset (Finset Nat)
def fours (P : Family) : Family := P.filter fun S => S.card = 4
def fam (xs : List Nat) : Family := (xs.map cells).toFinset
def send (e : Equiv.Perm Nat) (P : Family) : Family := P.image (fun S => S.image e)
def fixes (e : Equiv.Perm Nat) : Prop := ∀ i, 16 ≤ i → e i = i
def total (a : Nat → Nat) (S : Finset Nat) : Nat := ∑ i ∈ S, a i

theorem in_fam {xs : List Nat} {S : Finset Nat} :
    S ∈ fam xs ↔ ∃ x ∈ xs, cells x = S := by
  simp only [fam, List.mem_toFinset, List.mem_map]

theorem in_fours {P : Family} {S : Finset Nat} :
    S ∈ fours P ↔ S ∈ P ∧ S.card = 4 := by
  exact mem_filter

structure Eligible (F : List Nat) (P : Family) : Prop where
  sub : ∀ S ∈ P, S ⊆ range 16
  pair : ∀ S ∈ P, ∀ T ∈ P, (S ∩ T).Nonempty
  cap : (fours P).card ≤ 10
  chosen : fam F ⊆ fours P

structure Root (F : List Nat) : Prop where
  six : F.length = 6
  distinct : (F.map cells).Nodup
  size : ∀ x ∈ F, count x = 4
  small : ∀ x ∈ F, x < 2^16

structure Fits (F : List Nat) (s : Frame) : Prop where
  distinct : (s.fours.map cells).Nodup
  apart : ∀ S ∈ fam s.fours, S ∉ fam F
  size : ∀ x ∈ s.fours, count x = 4
  small : ∀ x ∈ s.fours, x < 2^16

def Has (F : List Nat) (s : Frame) (P : Family) : Prop :=
  ∀ x ∈ s.need F, cells x ∈ P

def Avoids (s : Frame) (P : Family) : Prop :=
  ∀ x ∈ s.deny, cells x ∉ P

structure Rest (F : List Nat) (s : Frame) (P : Family) (xs : List Nat) : Prop where
  further : Further F s xs
  distinct : (xs.map cells).Nodup
  exactRows : fam xs = (fours P \ fam F) \ fam s.fours

structure Invoice (B P : Family) (a : Nat → Nat) (d ell : Nat) : Prop where
  pos : 0 < d
  strict : 180 * total a (range 16) + 420 * ell < 615 * d
  top : ∀ S ∈ B, d ≤ total a S
  large : ∀ S ∈ P, 5 ≤ S.card → d ≤ total a S + ell
  credit : 6 * d + (∑ S ∈ (fours P \ B), (d - total a S)) ≤ ∑ S ∈ B, total a S

def Priced (B P : Family) : Prop := ∃ (a : Nat → Nat) (d ell : Nat), Invoice B P a d ell

def Pattern (allow : Kind → Prop) (P : Family) : Prop :=
  ∃ (k : Kind) (e : Equiv.Perm Nat), allow k ∧ fixes e ∧
    fam k.model ⊆ send e (fours P) ∧ (k ≠ Kind.eight → send e (fours P) = fam k.model)

end Heavy.Global
