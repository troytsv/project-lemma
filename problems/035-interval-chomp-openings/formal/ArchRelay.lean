import ArchProfile
import WCapeD0
import WCapeD1
import WCapeD2
import WCapeD3
import WCapeD4
import WCapeD5
import WCapeD6
import WCapeD7
import WCapeD8
import WCapeD9
import WCapeD10
import WCapeD11
namespace Current.Wide.Arch
open Interval Watch
noncomputable section
variable {a c k n i j r h g m u t x y b : Nat} {P Q : Pos}
namespace Relay
open Profile Cape

structure Token where
  s : Nat
  d : Bool
  q : Bool
  seen : Bool
deriving DecidableEq
abbrev Pool := List Token
abbrev Act := Nat → Slot → Nat

def step (f : Act) (t : Token) (x : Slot) : Token :=
  ⟨f t.s x, t.d ^^ x.d, t.q ^^ x.q, t.seen || x.q⟩

def options (t : Token) : List Slot := if t.seen then [lit,both] else [dark,lit,both]
def confirm (f : Act) (p r : Pool) :=
  p.all fun t=> (options t).all fun x=>r.contains (step f t x)

def Flows (f : Act) (p r : Pool) :=
  ∀ t, t ∈ p → ∀ x, x ∈ options t → step f t x ∈ r

theorem tested {f : Act} {p r : Pool} (e : confirm f p r=true) : Flows f p r := by
  intro t l x u
  exact List.contains_iff_mem.mp (List.all_eq_true.mp (List.all_eq_true.mp e _ l) _ u)

def two (a b : Nat) (s : Nat) (x : Slot) := hop b x.d (hop a x.q s)
def four (a b c d : Nat) (y : Bool) (s : Nat) (x : Slot) :=
  hop d y (hop c false (two a b s x))
def t1 : Act := fun t=>two A1 A2 (hop A0 true t)
def t2 : Act := two A3 A4
def t3 (y : Bool) : Act := fun t=>four A5 A6 A7 A8 y (hop A0 false t)
def t4 : Act := four A9 A10 A11 A12 true
def t5 : Act := four A13 A14 A15 A16 true
def t6 : Act := four A17 A18 A19 A20 true
def t7 : Act := fun t=>four A22 A23 A24 A25 true (hop A21 true t)
def t8 : Act := four A26 A27 A28 A29 true
def t9 : Act := fun t=>four A30 A31 A32 A33 true (hop A21 false t)
def t10 : Act := four A34 A35 A36 A37 true
def done (t : Token) (x y b : Bool) :=
  hop A44 false (hop A43 y (hop A42 b (hop A41 t.d (hop A40 false (hop A39 true (hop A38 x t.s))))))

def ok (t : Token) (x y b : Bool) :=
  ((t.q ^^ x)==y) && (!y || x) && (b || !(t.seen || x))
def last (b : Bool) (p : Pool) := p.all fun t=>[false,true].all fun x=>[false,true].all
  fun y=> !(ok t x y b) || done t x y b == 1

def End (b : Bool) (p : Pool) := ∀ t, t ∈ p → ∀ x y, ok t x y b=true → done t x y b=1

theorem closedEnd {b : Bool} {p : Pool} (e : last b p=true) : End b p := by
  intro t h x y v
  have m : ∀ z : Bool, z∈[false,true] := by intro z;cases z <;> simp
  have d:=List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp e _ h) _ (m x)) _ (m y)
  simpa [v] using d
#print axioms closedEnd
end Relay
end
end Current.Wide.Arch

