module

public import Lemma034.Loom

@[expose] public section

namespace Chomp.Loom
open Numbers Series Fan Exchange Box Spikes Actual Fence Band Circuit Garden Table
variable {Z : Chain.Net} {J d i j k a b p q r z x y : Nat}

def bare : Row → Row
  | .strip h s _ => .strip h s false
  | r => r

inductive Key where
  | mid (t : Nat)
  | base (r : Row)
  | fresh (h : Block)
  deriving DecidableEq

namespace Grid
variable (D : Grid Z)
def useful : Key → Prop
  | .mid t => t<D.length
  | .base r => D.valid r ∧ bare r=r
  | .fresh h => D.okay h
def slots := 100*(D.copies + D.length + Z.n + 1)
end Grid

def pkey (b : Bool) (d i : Nat) (s : Bool) : Key := .base (.strip ⟨b,d,i⟩ s false)

structure Numbering (D : Grid Z) where
  code : Key → Nat
  cap : ∀ a, D.useful a → code a<D.slots
  unique : ∀ a b, D.useful a → D.useful b → code a=code b → a=b
  pq : ∀ b d i, d<5 → i<D.copies → code (pkey b d i false)<code (pkey b d i true)
  order : ∀ b d i j, d<5 → i<j → j<D.copies → code (pkey b d i true)<code (pkey b d j false)

def cost (N : Nat) := (4*N+4)^52

structure Names (N : Nat) where
  val : Nat → Nat
  cap : ∀ i, i<N → val i<cost N
  strict : ∀ i j, i<j → j<N → val i<val j
  free : ∀ a b : List Nat, a.length≤24 → b.length≤24 →
    (∀ i ∈ a, i<N) → (∀ i ∈ b, i<N) →
    (a.map val).sum=(b.map val).sum →
    ∀ h : Nat → Int, (a.map h).sum=(b.map h).sum

end Chomp.Loom
