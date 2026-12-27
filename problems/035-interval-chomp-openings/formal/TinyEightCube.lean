import RegionCount

namespace Interval.Eight.Cube

/-- Bit m is set when cell k occurs in the support coded by m. -/
def plane (k : Nat) : Nat → Nat
  | 0 => 0
  | n+1 =>
    if k=n then ((1 <<< 2^n)-1) <<< 2^n
    else
      let u := plane k n
      u ||| (u <<< 2^n)

def sky (n : Nat) := (1 <<< 2^n)-1

def lift (n k p : Nat) := (p <<< 2^k) &&& plane k n

def duplicate (n k p : Nat) :=
  let b := p &&& (sky n ^^^ plane k n)
  b ||| lift n k b

def jam (n p : Nat) : Nat → Nat
  | 0 => p
  | k+1 => duplicate n (n-1-k) (jam n p k)

def exits (n p : Nat) : Nat → Nat
  | 0 => 0
  | k+1 => exits n p k ||| lift n (n-1-k)
      (if k+6<n then p else jam n p (k+7-n))

def either (r : Nat → Nat) : Nat → Nat
  | 0 => 0
  | k+1 => either r k ||| r k

def flip (r : Nat → Nat) : Nat → Nat
  | 0 => 0
  | k+1 => flip r k ^^^ r k

end Interval.Eight.Cube
