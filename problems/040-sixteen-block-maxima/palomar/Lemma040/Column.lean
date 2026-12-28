module

@[expose] public section

namespace Column
def half : Nat := 524288
def width (n : Nat) : Nat := 20 * (2 ^ n)
def ones : Nat → Nat
  | 0 => 1
  | n+1 => let r := ones n; r + (r <<< width n)
def pack : List Nat → Nat
  | [] => 0
  | p :: ps =>
    let a := pack ps
    a + ((a + p * ones ps.length) <<< width ps.length)
def flags (p : List Nat) (d : Nat) : Nat :=
  pack p.reverse + (half - d) * ones 16
def labels := List.range 16
def col (i : Nat) : Nat :=
  pack ((List.range 16).reverse.map fun j => if i == j then half else 0)
def touchAux (m : Nat) : Nat → Nat
  | 0 => 0
  | n+1 => let t := touchAux m n; if m.testBit n then col n ||| t else t
def touch (m : Nat) : Nat := touchAux m 16
def wanted : List Nat → Nat
  | [] => (half * ones 16) &&& (flags (List.replicate 16 1) 5)
  | m :: ms => touch m &&& wanted ms
def check (ms p : List Nat) (d : Nat) : Bool :=
  let t := wanted ms
  t &&& flags p d == t
def tally (m : Nat) : List Nat → Nat
  | [] => 0
  | p :: ps => tally m ps + if m.testBit ps.length then p else 0

def cost (p : List Nat) (m : Nat) : Nat := tally m p.reverse
def count (m : Nat) : Nat := cost (List.replicate 16 1) m
structure Row where
  fours : List Nat
  d : Nat
  p : List Nat

def shape : List Nat → Bool
  | [] => true
  | m :: ms => m < 65536 && count m == 4 &&
     ms.all (fun u => u != m && (m &&& u) != 0) && shape ms

def budget (a b : Nat) (r : Row) : Bool :=
  0 < b && 0 < r.d && r.d ≤ half && r.p.length == 16 &&
  r.p.sum < half && b * r.p.sum ≤ a * r.d

def listed (r : Row) : Bool :=
  7 ≤ r.fours.length && r.fours.length ≤ 14 && shape r.fours &&
  r.fours.all (fun m => decide (r.d ≤ cost r.p m))

def good (a b : Nat) (r : Row) : Bool :=
  budget a b r && listed r && check r.fours r.p r.d
-- Low end first. Each price field uses 19 bits. The four count uses
-- four bits, followed by 16 bits for each four. No high garbage.
def fields (w : Nat) : Nat → Nat → List Nat
  | 0, _ => []
  | n+1, x => (x % (2^w)) :: fields w n (x >>> w)

def decode (x : Nat) : Row :=
  ⟨fields 16 ((x >>> 323) % 16) (x >>> 327), x % half, fields 19 16 (x >>> 19)⟩

def canonical (x : Nat) : Bool :=
  (x >>> (327 + 16 * ((x >>> 323) % 16))) == 0

def pass (x : Nat) : Bool := canonical x && good 24 7 (decode x)
end Column
