module


@[expose] public section

/-! Arithmetic used by the relation certificates, without any project imports. -/
namespace Route7

abbrev V := Int × Int × Int × Int
abbrev Chart := List V
def O : V := (0,0,0,0)
def plus (x y : V) : V :=
  (x.1+y.1,x.2.1+y.2.1,x.2.2.1+y.2.2.1,x.2.2.2+y.2.2.2)
def minus (x y : V) : V :=
  (x.1-y.1,x.2.1-y.2.1,x.2.2.1-y.2.2.1,x.2.2.2-y.2.2.2)
def times (k : Int) (x : V) : V :=
  (k*x.1,k*x.2.1,k*x.2.2.1,k*x.2.2.2)
def refl (x y : V) := minus (times 2 x) y

def pairs {α : Type} : List α → List (α × α)
  | [] => []
  | x :: xs => xs.map (x,·) ++ pairs xs
def ordered (T : Chart) := pairs T ++ (pairs T).map Prod.swap
def diff (p : V × V) := minus p.1 p.2
def extras : List (V × V) → List (V × V)
  | [] => []
  | p :: ps =>
    if ps.any (fun q => diff p == diff q) then p :: extras ps else extras ps

abbrev Test := (V × V) × (V × V)
def events (T : Chart) := (extras (ordered T)).flatMap fun p => (pairs T).map (p,·)
def row (e : Test) : V := minus (times 2 (diff e.1)) (diff e.2)
def marks (T : Chart) := (events T).filter fun e => row e == O
def sums (T : Chart) := (pairs T).map fun p => plus p.1 p.2
def demandRows (T : Chart) :=
  (pairs (sums T)).map diff ++ (events T).map row

/-! For two minority labels u,v, every ordered label b in the larger class
must allow a representation of 2u-b avoiding u, and likewise for v. -/
abbrev Call (α : Type) := α × α × α × List α
def calls {α : Type} : List α → List (Call α)
  | u :: v :: B => B.map (fun x => (u,v,x,B)) ++ B.map (fun x => (v,u,x,B))
  | _ => []
def hitRows (f : Call V) : Chart :=
  let (u,v,x,B) := f
  (v::B).flatMap fun a => B.map fun b => minus (refl u x) (refl a b)

def rankRows (T : Chart) : Nat → Chart
  | 0 => demandRows T
  | i+1 => match (calls T)[i]? with
    | none => []
    | some f => hitRows f

def gate (T : Chart) : Nat → Bool
  | 0 => (marks T).length ≤ 3
  | i+1 => match (calls T)[i]? with
    | none => false
    | some f => !(hitRows f).contains O

end Route7
