module

public import Chomp026.Phase

@[expose] public section

namespace Six.Verify

structure Space where
  nm : Nat
  ns : Nat
  ms : Nat
  ss : Nat

structure Hop where
  mm : Nat
  ms : Nat
  ss : Nat

def mrow (R : Space) (b : Nat) := (R.ms >>> (128*b)) &&& (2^128-1)
def srow (R : Space) (b : Nat) := (R.ss >>> (64*b)) &&& (2^64-1)
def register (z ℓ : Nat) := digit z (ℓ+2)
def trans (B u h : Nat) := digit B (4*u+h)

def validS (j : Nat) (R : Space) (b d s w e : Nat) : Bool :=
  if j = 41 then e == (if s = 1 then 0 else d)
  else if d = 0 ∨ s = 0 then e == d
  else
    let z := srow R b
    b < R.ns && digit z 0 == d && digit z 1 == s && digit z 2 == w && digit z 3 == e

def validM (j : Nat) (R : Space) (b d p : Nat) (f : Nat → Nat) : Bool :=
  if j = 41 then d == p
  else
    let z := mrow R b
    b < R.nm && digit z 0 == d && digit z 1 == p &&
    register z 0 == f 0 && register z 1 == f 1 && register z 2 == f 2 &&
    register z 3 == f 3 && register z 4 == f 4 && register z 5 == f 5

def alive (k q j h : Nat) : Bool :=
  decide (q < k+h ∧ (q = 1 → j+6 ≤ 41))

def feed (T k q h : Nat) (f : Nat → Nat) (l : Nat) :=
  if l = 0 then trans T (f 0) (min (k+h) (q+2) - min k q)
  else trans T (f (l-1)) (min (k+h) (q+3) - min k q)

def useM (k q j A T : Nat) (D : Space) (z x y h : Nat) : Bool :=
  let d := trans A (digit z 0) h
  let p := trans A (digit z 1) h
  let b := digit x h
  let s := trans T (register z 5) (q - min k q)
  let e := if alive k q j h then
             (if j = 40 then (if s = 1 then 0 else d)
              else if b = 0 then 0 else digit (mrow D (b-1)) 0)
           else d
  (if alive k q j h then validS (norm (j+1)) D (digit y h) d s (5-j) e else true) &&
  ((e == 0 && p == 0) || validM (norm (j+1)) D (b-1) e p (feed T k q h (register z)))

def useS (k q j A T : Nat) (D : Space) (z x h : Nat) : Bool :=
  let w := digit z 2
  let v := min (k+h) (q+1 + if 41 ≤ j+w then 1 else 0) - min k q
  validS (norm (j+1)) D (digit x h)
    (trans A (digit z 0) h) (trans T (digit z 1) v) w (trans A (digit z 3) h)

def four (f : Nat → Bool) := f 0 && f 1 && f 2 && f 3

def every (p : Nat → Bool) : Nat → Bool
  | 0 => true
  | n+1 => p n && every p n

def subcheck (k q j A T : Nat) (R D : Space) (J : Hop) (i : Nat) :=
  let z := srow R i
  let x := (J.ss >>> (64*i)) &&& (2^64-1)
  four (useS k q j A T D z x)

def maincheck (k q j A T : Nat) (R D : Space) (J : Hop) (i : Nat) :=
  let z := mrow R i
  let x := (J.mm >>> (64*i)) &&& (2^64-1)
  let y := (J.ms >>> (64*i)) &&& (2^64-1)
  four (useM k q j A T D z x y)

def gate (k q j A T : Nat) (R D : Space) (J : Hop) : Bool :=
  four (fun h => trans A 0 h == 0 && trans T 0 h == 0) &&
  every (subcheck k q j A T R D J) R.ns &&
  every (maincheck k q j A T R D J) R.nm

theorem at4 {p : Nat → Bool} (ok : four p = true) {h : Nat} (lt : h < 4) : p h = true := by
  simp only [four,Bool.and_eq_true] at ok
  have : h=0 ∨ h=1 ∨ h=2 ∨ h=3 := by omega
  rcases this with rfl|rfl|rfl|rfl
  · exact ok.1.1.1
  · exact ok.1.1.2
  · exact ok.1.2
  · exact ok.2

theorem atEvery {p : Nat → Bool} {n : Nat} (ok : every p n = true)
    {i : Nat} (lt : i < n) : p i = true := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [every,Bool.and_eq_true] at ok
    by_cases hi : i=n
    · exact hi.symm ▸ ok.1
    · exact ih ok.2 (by omega)

end Six.Verify
