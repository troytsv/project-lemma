import Std

namespace Design13.TripleDeck

-- A natural number records the characteristic vector on {0,...,12}.
def subsets : Nat → Nat → List Nat
  | _, 0 => [0]
  | 0, _ + 1 => []
  | n + 1, k + 1 =>
    subsets n (k + 1) ++ (subsets n k).map (fun b => b + 2^n)

def translate (b s : Nat) : Nat :=
  ((b * 2^s) % 8192) + b / 2^(13-s)

def representatives (k : Nat) : List Nat :=
  (subsets 13 k).filter (fun b => (List.range 13).all (fun s => b ≤ translate b s))

def vector (tr : List Nat) (b : Nat) : List Nat :=
  let orbit := (List.range 13).map (translate b)
  tr.map (fun t => (orbit.countP (fun a => t &&& a == t)) % 3)

-- The base-three integer is just a sortable key for the vector sum.
def sumKey (a b : List Nat) : Nat :=
  (List.zipWith (fun x y => (x+y)%3) a b).foldr (fun x n => x+3*n) 0

def pairs : List (List Nat) → List Nat
  | [] => []
  | a :: more => ((a :: more).map (sumKey a)) ++ pairs more

-- Partition by successive binary digits. A key repeated anywhere reaches
-- a shared leaf of size at least two.
def distinct : Nat → List Nat → Bool
  | 0, xs => xs.length ≤ 1
  | _+1, [] | _+1, [_] => true
  | n+1, x::y::xs =>
    let (even, odd) := (x::y::xs).partition (fun a => a%2 == 0)
    distinct n (even.map (·/2)) && distinct n (odd.map (·/2))

def audit : Bool :=
  let tr := representatives 3
  let fo := representatives 4
  let vs := fo.map (vector tr)
  let sums := pairs vs
  tr.length == 22 && fo.length == 55 && sums.length == 1540 &&
    distinct 36 sums

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem checkPairSums : audit = true := by decide +kernel

#print axioms checkPairSums
end Design13.TripleDeck
