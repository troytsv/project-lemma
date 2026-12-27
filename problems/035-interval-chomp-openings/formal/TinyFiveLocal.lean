import TinyFivePhase
namespace Interval.Rotor.Verify

structure Space where
  nm : Nat
  ns : Nat
  ms : Nat
  ss : Nat

structure Hop where
  mm : Nat
  ms : Nat
  ss : Nat

def mrow (F : Form) (R : Space) (b : Nat) := (R.ms >>> ((16*(F.c+2))*b)) &&& (2^(16*(F.c+2))-1)
def srow (R : Space) (b : Nat) := (R.ss >>> (64*b)) &&& (2^64-1)
def register (z ℓ : Nat) := digit z (ℓ+2)
def trans (B u h : Nat) := digit B (4*u+h)

def validS (F : Form) (j : Nat) (R : Space) (b d s w e : Nat) : Bool :=
  if j = span F then e == (if s = 1 then 0 else d)
  else if d = 0 ∨ s = 0 then e == d
  else
    let z := srow R b
    b < R.ns && digit z 0 == d && digit z 1 == s && digit z 2 == w && digit z 3 == e

def every (p : Nat → Bool) : Nat → Bool
  | 0 => true
  | n+1 => p n && every p n

def validM (F : Form) (j : Nat) (R : Space) (b d p : Nat) (f : Nat → Nat) : Bool :=
  if j = span F then d == p
  else
    let z := mrow F R b
    b < R.nm && digit z 0 == d && digit z 1 == p &&
    every (fun i => register z i == f i) F.c

def alive (F : Form) (k q j h : Nat) : Bool :=
  decide (q < k+h ∧ (q = 1 → j+F.c ≤ span F))

def feed (T k q h : Nat) (f : Nat → Nat) (l : Nat) :=
  if l = 0 then trans T (f 0) (min (k+h) (q+2) - min k q)
  else trans T (f (l-1)) (min (k+h) (q+3) - min k q)

def useM (F : Form) (k q j A T : Nat) (D : Space) (z x y h : Nat) : Bool :=
  let d := trans A (digit z 0) h
  let p := trans A (digit z 1) h
  let b := digit x h
  let s := trans T (register z (F.c-1)) (q - min k q)
  let e := if alive F k q j h then
             (if j+1 = span F then (if s = 1 then 0 else d)
              else if b = 0 then 0 else digit (mrow F D (b-1)) 0)
           else d
  (if alive F k q j h then validS F (norm F (j+1)) D (digit y h) d s (F.c-1-j) e else true) &&
  ((e == 0 && p == 0) || validM F (norm F (j+1)) D (b-1) e p (feed T k q h (register z)))

def useS (F : Form) (k q j A T : Nat) (D : Space) (z x h : Nat) : Bool :=
  let w := digit z 2
  let v := min (k+h) (q+1 + if span F ≤ j+w then 1 else 0) - min k q
  validS F (norm F (j+1)) D (digit x h)
    (trans A (digit z 0) h) (trans T (digit z 1) v) w (trans A (digit z 3) h)

def four (f : Nat → Bool) := f 0 && f 1 && f 2 && f 3

def subcheck (F : Form) (k q j A T : Nat) (R D : Space) (J : Hop) (i : Nat) :=
  let z := srow R i
  let x := (J.ss >>> (64*i)) &&& (2^64-1)
  four (useS F k q j A T D z x)

def maincheck (F : Form) (k q j A T : Nat) (R D : Space) (J : Hop) (i : Nat) :=
  let z := mrow F R i
  let x := (J.mm >>> (64*i)) &&& (2^64-1)
  let y := (J.ms >>> (64*i)) &&& (2^64-1)
  four (useM F k q j A T D z x y)

def gate (F : Form) (k q j A T : Nat) (R D : Space) (J : Hop) : Bool :=
  four (fun h => trans A 0 h == 0 && trans T 0 h == 0) &&
  every (subcheck F k q j A T R D J) R.ns &&
  every (maincheck F k q j A T R D J) R.nm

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

end Interval.Rotor.Verify



namespace Interval.Rotor.Verify

def node (F : Form) (k q : Nat) (A T : Matrix) (R : Nat → Space) (J : Nat → Hop) (j : Nat) : Prop :=
  gate F k q j (A j) (T j) (R (norm F j)) (R (norm F (j+1))) (J j) = true

structure Pass (F : Form) (k q : Nat) (A T : Matrix) (d p : Nat)
    (R : Nat → Space) (J : Nat → Hop) : Prop where
  root : validM F 0 (R 0) 0 d p (fun _ => 1) = true
  ok : ∀ j, j < span F → node F k q A T R J j

def Done (F : Form) (k q : Nat) (A T : Matrix) (d p : Nat) : Prop :=
  ∃ R J, Pass F k q A T d p R J

theorem upto {n : Nat} {P : Nat → Prop} (start : ∀ j, j < n → P j) (endPt : P n) :
    ∀ j, j < n+1 → P j := by
  intro j hj
  rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj) with h|h
  · exact start j h
  · exact h.symm ▸ endPt

theorem base {P : Nat → Prop} : ∀ j, j < 0 → P j := fun j h => False.elim (Nat.not_lt_zero j h)

end Interval.Rotor.Verify

