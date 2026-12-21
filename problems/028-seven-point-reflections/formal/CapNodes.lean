import CapRows

/-! Conditions used to select the next equation. The first one or two
labels may be distinguished, the remaining labels can be permuted. -/
namespace Route38
open Route7

def front (mode : Nat) : Nat :=
  if mode < 2 then 0 else if mode == 2 then 1 else 2

def possible (T : Chart) (u v x : V) : Chart :=
  (T.filter (· != u)).flatMap fun a =>
    (T.filter fun b => b != u && b != v).map fun b =>
      minus (refl u x) (refl a b)

def pending (T : Chart) (u v x : V) : Bool :=
  T.contains x && x != u && x != v && !(possible T u v x).contains O

inductive Rule where
  | colour (F : Chart)
  | ask (u v x y : V)

def admitRule (S : Region) : Rule → Bool
  | .colour F => S.2 == 1 && broad S.1 F
  | .ask u v x y =>
      2 ≤ S.2 && (S.1.take (front S.2)).contains u && (S.1.take (front S.2)).contains v &&
      (S.2 == 2 || u != v) && pending S.1 u v x &&
      (S.2 != 4 || (x != y && pending S.1 u v y))

def required (S : Region) : Rule → Chart
  | .colour F => broadRows S.1 F
  | .ask u v x y =>
      possible S.1 u v x ++ (if S.2 == 4 then possible S.1 u v y else [])

def fits (S D : Region) (m : Link) : Bool :=
  covers (S.1,0) (D.1,0) m &&
    (D.2 == 0 || (S.2 == D.2 &&
       (S.1.map (src m)).take (front S.2) == (D.1.map (dst m)).take (front D.2)))

def link (S : Region) (next : List Region) (m : Link) : Bool :=
  match next[m.child]? with
  | none => false
  | some D => fits S D m

abbrev Task := Region × Rule × ProofData

def checks (next : List Region) (q : Task) : Bool :=
  let (S,r,data) := q
  S.1.length == 7 && admitRule S r && data.1.all (link S next) &&
    addresses S.1 data.1 (required S r) data.2

def detEval (r x : V) : Int := r.2.1*x.1 - r.1*x.2.1

def trace (T : Chart) (r : V) : List Nat :=
  let L := T.map (detEval r)
  let lo := L.foldl min 0
  L.map fun a => (a-lo).toNat

def line (T : Chart) (r : V) : Bool :=
  r == O || (r.2.2 == (0,0) && (r.1 != 0 || r.2.1 != 0) && CapGrid.keep (trace T r))

def endCheck (q : Region × Rule) : Bool :=
  let (S,r) := q
  S.1.length == 7 && admitRule S r && (S.1.all fun x => x.2.2 == (0,0)) &&
    (required S r).all (line S.1)
end Route38
