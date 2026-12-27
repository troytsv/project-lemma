module

public import Lemma034.WeftEntire

@[expose] public section

namespace Chomp.Loom
open Numbers Series Fan Exchange Box Spikes Actual Fence Band Circuit Garden Table
variable {Z : Chain.Net} {J d i j k a b p q r z x y : Nat}

/- Vertex Z.n is the switch. Auxiliary targets come first, then D, then C. -/
structure Grid (Z : Chain.Net) where
  count : Nat
  on : Nat → Nat → Prop
  odd : count%2=1
  gate : num count (on Z.n)%2=0
  row : ∀ i, i<Z.n → num count (on i)%2=1
  head : ∀ i, i<Z.n →
    (num count (fun t => on i t ∧ on Z.n t)%2=1 ↔ Z.head i)
  link : ∀ i j, i<Z.n → j<Z.n → i≠j →
    (num count (fun t => ¬on Z.n t ∧ on i t ∧ on j t)%2=1 ↔ Z.link i j)
  few : ∀ i j k, i≤Z.n → j≤Z.n → k≤Z.n → i≠j → i≠k → j≠k →
    ∀ t, t<count → on i t → on j t → ¬on k t

/- b selects a panel, d a width, and i a block within it. -/
structure Block where
  b : Bool
  d : Nat
  i : Nat
  deriving DecidableEq
inductive Row where
  | act (i : Nat)
  | pad
  | port (j : Nat) (copy : Bool)
  | strip (u : Block) (s l : Bool)
  deriving DecidableEq
inductive Cell where
  | raw (r : Row)
  | comp (r : Row) (t : Nat)
  | dot (t : Nat)
  deriving DecidableEq

def fixed (j : Nat) : List Nat := ports[j]?.getD []

def kind (i : Nat) := if i<9 then i else if i=9 then 10 else 9

def panel (b : Bool) : List Nat := if b then fixed 3 else fixed 2

def last : Row := .port 18 true

namespace Grid
variable (D : Grid Z)
def length := D.count+10
def copies := 3*D.length+16
def okay (u : Block) := u.d<5 ∧ u.i<D.copies
def valid : Row → Prop
  | .act i => i≤Z.n
  | .pad => Z.n%2=0
  | .port j _ => j<19
  | .strip u _ _ => D.okay u

def bit : Row → Nat → Prop
  | .act i, t => 10≤t ∧ D.on i (t-10)
  | .pad, t => t=9
  | .port j _, t => kind t ∈ fixed j
  | .strip u _ _, t => kind t ∈ panel u.b

def lone (j : Nat) := ∃ i, i≤Z.n ∧ D.on i j ∧ ∀ k, k≤Z.n → D.on k j → k=i

def marked (t : Nat) := t∈ink ∨ (t=9 ∧ Z.n%2=0) ∨ (10≤t ∧ D.lone (t-10))

def good : Cell → Prop
  | .raw r => D.valid r
  | .comp r t => D.valid r ∧ t<D.length ∧ D.bit r t
  | .dot t => t<D.length ∧ D.marked t

def entry : Cell → Nat → Prop
  | .raw r, t => D.bit r t
  | .comp _ j, t | .dot j, t => t=j

def rows (u : Cell → Nat) : Pool := fun x => ∃ c, D.good c ∧ x=u c
def tops (f : Nat → Nat) : Pool := fun z => ∃ i, i<D.length ∧ z=f i
def cols (f : Nat → Nat) : Pool := fun z => ∃ i, i<D.count ∧ z=f (10+i)
def vars (u : Cell → Nat) : Pool := fun x => ∃ i, D.valid (.act i) ∧ x=u (.raw (.act i))
end Grid

def aux (f : Nat → Nat) : Pool := fun z => z=f 9
def coin (u : Cell → Nat) (i : Nat) := u (.raw (.act i))
def spot (u : Cell → Nat) (i : Nat) := u (.dot i)

def stopper (j : Nat) := j=13 ∨ j=14 ∨ j=16 ∨ j=18
def guard (u : Cell → Nat) : Pool := fun x => ∃ j, stopper j ∧ x=u (.raw (.port j false))

namespace Grid
variable (D : Grid Z)
def wing (u : Cell → Nat) (b : Bool) : Pool :=
  fun x => ∃ h s l, D.okay h ∧ h.b=b ∧ x=u (.raw (.strip h s l))
def team (u : Cell → Nat) : Pool := fun x =>
  (∃ b, D.wing u b x) ∨ ∃ j c, 13≤j ∧ j<19 ∧ x=u (.raw (.port j c))
end Grid

def misses (f : Nat → Nat) (b : Bool) := see f (if b then west else east)

structure Readout (D : Grid Z) (J : Nat) (u : Cell → Nat) (f : Nat → Nat) : Prop where
  lo : ∀ c, D.good c → u c<6*J
  hi : ∀ i, i<D.length → f i<6*J
  key : ∀ c r, D.good c → D.good r → u c=u r → c=r
  tab : ∀ i j, i<D.length → j<D.length → f i=f j → i=j
  hit : ∀ c i, D.good c → i<D.length → (hits (D.rows u) (u c) (f i) ↔ D.entry c i)

end Chomp.Loom
