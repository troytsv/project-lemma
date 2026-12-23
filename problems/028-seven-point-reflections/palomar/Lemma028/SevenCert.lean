module

public import Lemma028.SevenRows
public import Lemma028.Planar

@[expose] public section

namespace Route7

abbrev Region := Chart × Nat
def last (b : ZoneSeven.Box) : Region := (b.1.map (fun p => (p.1,p.2,0,0)),0)

/-- Delete a nonzero coordinate of the parameter relation by cross multiplication. -/
def pick (r x : V) : Int :=
  if r.1 != 0 then x.1 else if r.2.1 != 0 then x.2.1
    else if r.2.2.1 != 0 then x.2.2.1 else x.2.2.2
def proj (r x : V) : V := minus (times (pick r r) x) (times (pick r x) r)

structure Link where
  axis : V
  child : Nat
  den : Int
  origin : V
  a : V
  b : V
  c : V

def src (m : Link) (x : V) : V := times m.den (proj m.axis x)
def dst (m : Link) (y : V) : V :=
  plus (plus m.origin (times y.1 m.a)) (plus (times y.2.1 m.b) (times y.2.2.1 m.c))

def covers (S D : Region) (m : Link) : Bool :=
  let P := S.1.map (src m)
  let Q := D.1.map (dst m)
  m.den != 0 && pick m.axis m.axis != 0 && D.1.length == 7 &&
    (P.all fun x => Q.contains x) &&
    (D.2 == 0 || (D.2 == 1 && S.2 == 1) || (D.2 > 1 && S.2 > 1 && P == Q))

def linkOK (S : Region) (next : List Region) (m : Link) : Bool :=
  match next[m.child]? with
  | none => false
  | some D => covers S D m

/-- An address below 343 encodes three indices giving a forbidden progression
or label coincidence. Otherwise it points to a lower-dimensional chart. -/
def address (T : Chart) (links : List Link) (r : V) (i : Nat) : Bool :=
  if r == O then true
  else if i < 343 then
    match T[i / 49]?, T[i / 7 % 7]?, T[i % 7]? with
    | some x, some y, some z => x != y && proj r (minus (refl x y) z) == O
    | _, _, _ => false
  else
    match links[i-343]? with
    | none => false
    | some m => proj r m.axis == O

def addresses (T : Chart) (links : List Link) : Chart → List Nat → Bool
  | [], [] => true
  | r::rs, i::is => address T links r i && addresses T links rs is
  | _,_ => false

abbrev ProofData := List Link × List Nat

def verify (next : List Region) (S : Region) (cert : ProofData) : Bool :=
  S.1.length == 7 && S.2 > 0 && gate S.1 (S.2-1) &&
  cert.1.all (linkOK S next) &&
  addresses S.1 cert.1 (rankRows S.1 (S.2-1)) cert.2

def batch (next : List Region) (entries : List (Region × ProofData)) : Bool :=
  entries.all fun e => verify next e.1 e.2

end Route7
