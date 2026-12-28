module

public import Lemma040.NinthBits

@[expose] public section

namespace Heavy
open Column
set_option autoImplicit false

def fourPaid (p : List Nat) (cut : Nat) (exceptions : List Nat) : Nat :=
  if cut = 0 then half * ones 16 else flags p cut ||| Ninth.marks exceptions

/-- The base selects all transversals of size at least four. Only the exact
excluded masks bypass both tests. Rank exceptions and a zero cutoff bypass
the four-set test alone. -/
def paidBits (req exc : List Nat) (p : List Nat) (d5 cut : Nat)
    (exceptions : List Nat) : Bool :=
  let base := Ninth.baseFour req
  let big := wanted []
  let four := Ninth.baseFour [] ^^^ big
  let paid := (big &&& flags p d5) ||| (four &&& fourPaid p cut exceptions)
  base &&& (Ninth.marks exc ||| paid) == base

def loss (v : Nat → Nat) (d : Nat) (xs : List Nat) : Nat :=
  (xs.map fun x => d - v x).sum

/-- Entry i is the destination of source bit i, starting at the low bit. -/
def move : List Nat → Nat → Nat
  | [], _ => 0
  | a :: p, x => (if x.testBit 0 then 2^a else 0) ||| move p (x >>> 1)

/-- The image of all sixteen source bits must cover all sixteen destinations.
Check the range before computing any power with a supplied exponent. -/
def validPerm (p : List Nat) : Bool :=
  p.length == 16 && p.all (fun a => decide (a < 16)) && move p 65535 == 65535

structure Quote where
  d : Nat
  p : List Nat
  ell : Nat
  cut : Nat
  exceptions : List Nat

def Quote.value (q : Quote) : Nat → Nat := cost q.p

def Quote.reserve (q : Quote) (r : Nat) : Nat :=
  r * (q.d - q.cut) + loss q.value q.cut q.exceptions

/-- A quote for an explicit remaining pool. The surcharge applies only to
larger masks. No use of the positive improvement from surplus credit. -/
def quoteOK (F G req exc : List Nat) (q : Quote) (r first : Nat) : Bool :=
  (q.p.length == 16 && q.p.sum < half && 0 < q.d && q.d < half && q.cut ≤ q.d) &&
  (180 * q.p.sum + 420 * q.ell < 615 * q.d &&
    F.all (fun x => decide (q.d ≤ q.value x)) &&
    6 * q.d + loss q.value q.d G + (first + q.reserve r) ≤ (F.map q.value).sum) &&
  paidBits req exc q.p (q.d - q.ell) q.cut q.exceptions

def fourMask (x : Nat) : Bool := x < 65536 && count x == 4

def unionBits : List Nat → Nat
  | [] => 0
  | a :: t => a ||| unionBits t

/-- 'known' is this cut's closed alternatives, usable for transport.
When entering a new cut, freeze them along with the earlier bans. -/
structure Frame where
  fours : List Nat
  larger : List Nat
  banned : List Nat
  known : List Nat
  deriving DecidableEq

def initial : Frame := ⟨[], [], [], []⟩

def Frame.need (s : Frame) (F : List Nat) := s.larger ++ s.fours ++ F
def Frame.deny (s : Frame) := s.known ++ s.banned
def Frame.taken (s : Frame) (F : List Nat) := s.fours ++ F ++ s.deny
def Frame.next (s : Frame) (xs : List Nat) : Frame :=
  ⟨s.fours, s.larger, s.deny, xs⟩
def Frame.child (s : Frame) (x : Nat) : Frame :=
  if count x == 4 then ⟨x :: s.fours, s.larger, s.deny, []⟩
  else ⟨s.fours, x :: s.larger, s.deny, []⟩

def lastQuote (F : List Nat) (s : Frame) (q : Quote) : Bool :=
  s.fours.length ≤ 4 &&
  quoteOK F s.fours (s.need F) (s.taken F) q (4 - s.fours.length) 0

def fresh (F : List Nat) (s : Frame) (x : Nat) : Bool :=
  x < 65536 && !(s.deny.contains x) &&
    (s.need F).all (fun a => x != a && (x &&& a) != 0)

def canOpen (F : List Nat) (s : Frame) (x : Nat) : Bool :=
  fresh F s x && ((count x == 4 && s.fours.length < 4) || 5 ≤ count x)

def groupQuote (F : List Nat) (s : Frame) (J : List Nat) (y : Nat) (q : Quote) : Bool :=
  (s.fours.length < 4 && 2 ≤ J.length && J.contains y &&
    J.all (fun a => fourMask a && fresh F s a) &&
    J.all (fun a => decide (q.value y ≤ q.value a))) &&
  quoteOK F s.fours (unionBits J :: s.need F) (y :: s.taken F)
    q (3 - s.fours.length) (q.d - q.value y)

/-- Equality of the two underlying sets, not simultaneous pointwise fixation. -/
def carries (p xs ys : List Nat) : Bool :=
  let moved := xs.map (move p)
  moved.all ys.contains && ys.all moved.contains

/-- Exact sources are earlier in this cut. The old bans need not be stable. -/
def transfer (F : List Nat) (s : Frame) (p src : List Nat) : Bool :=
  (validPerm p && carries p F F && carries p s.fours s.fours &&
    carries p s.larger s.larger) &&
  (!src.isEmpty && src.all s.known.contains &&
    src.all (fun x => !(s.deny.contains (move p x))))

inductive Kind where
  | six1 | six2 | grid | special | seven | eight

def Kind.model : Kind → List Nat
  | .six1 => [4896,5264,9536,18816,36352,61440]
  | .six2 => [4896,9536,18816,32992,36352,61440]
  | .grid => [15,113,402,676,1224,1793,6273]
  | .special => [15,113,897,1170,2338,4372,1572]
  | .seven => [1313,1162,786,2146,2316,1108,676]
  | .eight => [2193,1313,1162,786,2146,2316,1108,676]

def noMore (F : List Nat) (s : Frame) : Bool :=
  s.fours.length == 4 ||
    paidBits (s.need F) (s.taken F) (List.replicate 16 0) 0 1 []

def endCase (F : List Nat) (s : Frame) (k : Kind) (p : List Nat) : Bool :=
  (validPerm p && carries p (F ++ s.fours) k.model) &&
  match k with
  | .eight => true
  | _ => noMore F s

inductive Op where
  | enter (x : Nat)
  | bundle (J : List Nat) (y : Nat) (q : Quote)
  | image (p src : List Nat)
  | pay (q : Quote)
  | exit (k : Kind) (p : List Nat)

/-- A suspended parent's new singleton is inaccessible until the entire
child is closed. Only a successful payment or a listed structural exit pops. -/
def step (F : List Nat) (op : Op) : List Frame → Option (List Frame)
  | [] => none
  | s :: ss => match op with
    | .enter x => if canOpen F s x then some (s.child x :: s.next [x] :: ss) else none
    | .bundle J y q => if groupQuote F s J y q then some (s.next J :: ss) else none
    | .image p xs => if transfer F s p xs then
        some ({s with known := xs.map (move p) ++ s.known} :: ss) else none
    | .pay q => if lastQuote F s q then some ss else none
    | .exit k p => if endCase F s k p then some ss else none

def run (F : List Nat) : List Op → List Frame → Option (List Frame)
  | [], s => some s
  | op :: ops, s => (step F op s).bind (run F ops)

/-- Pages hold literal cut states for kernel reduction. Every intermediate
state must be the very one used as input by the next page. -/
inductive Linked (F : List Nat) : List (List Op) → List Frame → Prop
  | nil : Linked F [] []
  | more {ops pages s t} : run F ops s = some t → Linked F pages t →
      Linked F (ops :: pages) s

def Certified (F : List Nat) (pages : List (List Op)) : Prop :=
  (F.length == 6 && shape F) = true ∧ Linked F pages [initial]

end Heavy
