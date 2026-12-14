module

@[expose] public section

/- Pinned Lean 4.36.0. Relative letters 0,1,2,3. -/
namespace Six

def norm (j : Nat) : Nat := if j = 17 then 15 else j

def stage (a i : Nat) : Nat :=
  if i < 15 then i else if i + 24 < a then 15 + (i-15)%2 else i + 41 - a

def digit (u i : Nat) : Nat := (u >>> (16*i)) &&& 65535

abbrev Matrix := Nat → Nat

def step (B : Matrix) (j s h : Nat) : Nat := digit (B j) (4*s+h)

def dfa (B : Matrix) (a i s h : Nat) : Nat := step B (stage a i) s h

end Six
