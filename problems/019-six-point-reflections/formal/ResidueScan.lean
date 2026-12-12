import Packed
import Reps019
import FiveData

namespace Scan019
open Packed019 Prime019

/-- A row stores the five points, then optional affine witnesses for their sixth points. -/
abbrev Row := List ℕ × ℕ
abbrev Pool := List Row

def lookup (word index : ℕ) := (word / 2^(24*index)) % 2^24

/-- A proposed affine map from one of the indicated source sets onto the input. -/
def maps (p : ℕ) (sources : List (List ℕ)) (input : List ℕ) (key : ℕ) : Bool :=
  let d := key % p
  let t := (key / p) % p
  match sources[key / p / p]? with
  | none => false
  | some xs => d != 0 && pack (xs.map (fun x => (t + d*x) % p)) == pack input

def extra (p z : ℕ) (xs : List ℕ) : List ℕ :=
  z :: (xs.map (residue p z) ++ xs.map (fun x => residue p x z))

def extend (p : ℕ) (row : Row) : Bool :=
  let xs := row.1
  let m := pack (values p xs)
  (xs.all (fun x => x < p)) && (List.range p).all (fun z =>
    (m / mark z) % 2 == 1 ||
    Reps019.score p < (m ||| pack (extra p z xs)) % 63 ||
    badAP p (z :: xs) || maps p (Reps019.reps p) (z :: xs) (lookup row.2 z))

def chart (p : ℕ) (first : Bool) (x y : ℕ) : List ℕ :=
  if first then [0,1,3,x,y] else [0,1,x,(x+2)%p,y]

def five (p : ℕ) (pool : Pool) (xs : List ℕ) (key : ℕ) : Bool :=
  21 < pack (values p xs) % 63 ||
  pack xs % 63 < 5 ||
  badAP p xs || maps p (pool.map Prod.fst) xs key

def both (p : ℕ) (pool : Pool) (words : List (ℕ × ℕ)) : Bool :=
  (List.range p).all fun x =>
    let ws := words[x]?.getD (0,0)
    (List.range p).all fun y =>
      five p pool (chart p true x y) (lookup ws.1 y) &&
      five p pool (chart p false x y) (lookup ws.2 y)

def catalogue (p : ℕ) (pool : Pool) (keys : List ℕ) : Bool :=
  (List.range Reflection019.fiveCatalogue.length).all fun i =>
    maps p (pool.map Prod.fst) ((Reflection019.fiveCatalogue[i]?.getD []).map Int.toNat)
      (keys[i]?.getD 0)

def valid (p : ℕ) (pool : Pool) (small : List (ℕ × ℕ)) (large : List ℕ) : Bool :=
  (pool.all (extend p)) && (if p < 83 then both p pool small else catalogue p pool large)
def Checked (p : ℕ) : Prop :=
  ∃ pool small large, valid p pool small large = true
end Scan019
