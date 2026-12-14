module

public import Deletion019.Score27

@[expose] public section

namespace Score27Path
open Finset Modular019
variable {K : Type*} [CommRing K] [DecidableEq K]

/-- The shared ordered pair is (a,b). The Boolean says whether it is the pair of centers. -/
structure Match (A : Finset K) (side : Bool) (r a b c d : K) : Prop where
  ha : a ∈ A
  hb : b ∈ A
  hc : c ∈ A
  hd : d ∈ A
  ab : a ≠ b
  ac : a ≠ c
  ad : a ≠ d
  bc : b ≠ c
  bd : b ≠ d
  cd : c ≠ d
  eqs : if side then 2*a-c = r ∧ 2*b-d = r else 2*c-a = r ∧ 2*d-b = r

def FormA (A : Finset K) : Prop :=
  ∃ z t x y : K, t ≠ 0 ∧ A = {z,z+t,x,x+t,y,y+2*t}

def FormB (A : Finset K) : Prop :=
  ∃ z t x y : K, t ≠ 0 ∧ A = {z,z+t,x,x+2*t,y,y+2*t}

def FormC (A : Finset K) : Prop :=
  ∃ z t x y : K, t ≠ 0 ∧ A = {z,z+t,x,x+2*t,y,y+4*t}

def FormD (A : Finset K) : Prop :=
  ∃ z t x y : K, t ≠ 0 ∧ A = {z,z+t,z+4*t,x,x+2*t,y}

def FormE (A : Finset K) : Prop :=
  ∃ z t x y : K, t ≠ 0 ∧ A = {z,z+t,z-4*t,x,x+2*t,y}

end Score27Path
