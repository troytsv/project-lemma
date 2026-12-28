module

public import Lemma040.C16Fours
public import Lemma040.C16Group

@[expose] public section

namespace Capacity16.Pencil7
open Finset
set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 3000

abbrev Mask := Finset Nat
abbrev Family := Finset Mask

def pencils7 : Family :=
  {{0,5,8,10}, {1,3,7,10}, {1,4,8,9}, {1,5,6,11},
   {2,3,8,11}, {2,4,6,10}, {2,5,7,9}}

/-- Interior classes numbered 0 to 3. -/
def cls (i : Nat) : Mask := {3*i,3*i+1,3*i+2}

/-- Complementary edges have consecutive indices 2j, 2j+1. -/
def edge : Nat → Mask
  | 0 => {12,15}
  | 1 => {13,14}
  | 2 => {12,14}
  | 3 => {13,15}
  | 4 => {12,13}
  | _ => {14,15}

def test (i e : Nat) : Mask := cls i ∪ edge e
def onEdge (e : Nat) : Family := (range 4).image (fun i => test i e)
def tests : Family := (range 6).biUnion onEdge
def pair (j : Nat) := onEdge (2*j) ∪ onEdge (2*j+1)

/-- Modes 0–3 require both tests, with one common class.
    Modes 4 and 5 allow only the indicated side, including no test at all. -/
def need (j t : Nat) : Family :=
  if t < 4 then {test t (2*j),test t (2*j+1)} else ∅
def permit (j t : Nat) : Family :=
  if t < 4 then need j t else onEdge (2*j+(t-4))

abbrev Profile := Nat × Nat × Nat
def upper (p : Profile) : Family := permit 0 p.1 ∪ permit 1 p.2.1 ∪ permit 2 p.2.2
def lower (p : Profile) : Family := need 0 p.1 ∪ need 1 p.2.1 ∪ need 2 p.2.2

/-- The order of the sixteen price records. 0 is the triangle and 1 the star. -/
def code : Nat → Profile
  | 0 => (5,4,4)
  | 1 => (4,4,4)
  | 2 => (0,4,4)
  | 3 => (1,4,4)
  | 4 => (0,0,4)
  | 5 => (0,1,4)
  | 6 => (1,1,4)
  | 7 => (1,2,4)
  | 8 => (0,0,0)
  | 9 => (0,0,1)
  | 10 => (0,1,1)
  | 11 => (0,1,2)
  | 12 => (1,1,1)
  | 13 => (1,1,2)
  | 14 => (1,2,2)
  | _ => (1,2,3)

def allowed (r : Nat) := upper (code r)
def required (r : Nat) := lower (code r)

def send (f : Nat → Nat) (A : Family) : Family := A.image (fun S => S.image f)
def pull (e : Equiv.Perm Nat) (w : Mask → Nat) : Mask → Nat := fun X => w (X.image e.symm)
def fixes (f : Nat → Nat) : Prop := ∀ i, 16 ≤ i → f i = i

/-- A consumer can use the original weights without shrinking any mask. -/
structure Normal (k v r : Nat) (B : Family) (u : Mask → Nat) : Prop where
  idx : r < 16
  wt : Weighted k v B u
  size : ∀ S ∈ B, 4 ≤ S.card
  grid : Weighted.fours B = pencils7
  tests_ok : ∀ S ∈ B, S ∈ tests → S ∈ allowed r
  must : required r ⊆ B

end Capacity16.Pencil7
