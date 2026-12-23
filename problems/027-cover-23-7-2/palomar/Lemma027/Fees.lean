module

public import Lemma027.Machine

@[expose] public section

namespace SmallSeven.Machine

def total (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | k+1 => total f k + f k

def isum (f : Nat → Int) : Nat → Int
  | 0 => 0
  | k+1 => isum f k + f k

def bit (p j : Nat) : Nat := (p.testBit j).toNat
def count (p : Nat) := total (bit p) 15
def meet (p q : Nat) := count (p &&& q)

structure Tall where
  five : Hits
  six : Nat
  seven : Nat
  eight : Nat
  nine : Nat

def tall : Nat → Tall
  | 0 => ⟨zero,0,0,0,0⟩
  | i+1 =>
    let t := tall i
    let s := lane i
    ⟨add t.five s, t.six ||| (t.five.five &&& s), t.seven ||| (t.six &&& s),
        t.eight ||| (t.seven &&& s), t.nine ||| (t.eight &&& s)⟩

def oversized (n : Nat) (t : Tall) : Nat :=
  if n = 10 then t.six else if n = 11 then t.seven else if n = 12 then t.eight
  else if n = 13 then t.nine else 0

def high (n w : Nat) : Nat :=
  (budgets n w n).legal &&& dropMask (tall 15).five.five (oversized n (tall 15))

def pack : List Nat → Nat
  | [] => 0
  | p::ps => (1 <<< p) ||| pack ps

abbrev Price := Int × List Int

def rate (v : Price) (i : Nat) := v.2[i]?.getD 0
def cost (v : Price) (p : Nat) : Int :=
  v.1 + isum (fun j => if p.testBit j then rate v j else 0) 15
def demand (n w : Nat) (v : Price) : Int :=
  23*v.1 + 7*isum (rate v) 15 - isum (fun i => cost v (row w i)) n

def pay (n w : Nat) (ps : List Nat) : List (Nat × Price) → Price → Bool
  | [], v => decide (demand n w v > 0) && ps.all (fun p => decide (cost v p ≤ 0))
  | (x,v)::vs, endv =>
    decide (demand n w v > cost v x) &&
    ps.all (fun p => (p &&& x == 0) || decide (cost v p ≤ 0)) &&
    pay n w (ps.filter (· != x)) vs endv

def finish (n w : Nat) (ps : List Nat) (vs : List (Nat × Price)) (v : Price) : Bool :=
  dropMask (high n w) (pack ps) == 0 && pay n w ps vs v

end SmallSeven.Machine
