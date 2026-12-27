import Transport
namespace EdgePass
open Interval Rim
noncomputable section
variable {a c x y : Nat} {P : Board}

def Shut (a c : Nat) (P : Board) := ∀ x y, initial a c x → P y → D a c x y → P x

theorem Shut.after (_s : Size a c) (u : Shut a c P) (t : Nat) : Shut a c (cut a c P t) :=
  fun x y i p d => ⟨u x y i p.1 d,fun h => p.2 (D.trans h d)⟩

theorem full (_s : Size a c) : Shut a c (initial a c) := fun _ _ p _ _ => p

def Jay (a c x : Nat) := a+c+2≤x ∧ x<2*a+4-2*c
def High (a c x : Nat) := 2*a+3≤x ∧ x<2*a+c+1
def jCount (a c : Nat) (P : Board) := pop P (a+c+2) (2*a+4-2*c)
def hCount (a c : Nat) (P : Board) := pop P (2*a+3) (2*a+c+1)
def plain (a c x : Nat) := x<a+4-2*c ∨ a-3≤x ∧ x<a+c+1

structure Strips (a c : Nat) : Prop where
  one : ∀ {P}, Shut a c P → front P=7 → (∀ x, P x → plain a c x) →
    N c P%2=0 → O a c P%2=0 → (back a P=1 ∨ back a P=2 ∨ back a P=7 ∨ twoBit (back a P)) →
    Z a c P%2=0 → Good a c P
  three : ∀ {P}, Shut a c P → Deck a c P → N c P%2=0 → O a c P%2=0 → edge a P=1 →
    Z a c P%2=1 → Good a c P
  five : ∀ {P}, Shut a c P → Deck a c P → N c P%2=0 → O a c P%2=0 → edge a P=2 →
    Z a c P%2=0 → Good a c P
  six : ∀ {P}, Shut a c P → Floor a c P → (∀ x, P x → plain a c x ∨ Jay a c x ∨ High a c x) →
    (∀ x y, Jay a c x → P x → High a c y → P y → x+a+1<y+c) →
    N c P%2=0 → O a c P%2=1 → edge a P=2 → Z a c P%2=1 → toe a P=1 →
    jCount a c P%2=0 → hCount a c P%2=0 → Good a c P
  switch : ∀ {P}, Shut a c P → Floor a c P →
    (∀ x, P x → plain a c x ∨ x=a+c+1 ∨ Jay a c x) →
    P (a+c+1) → O a c P%2=1 → edge a P=2 → Z a c P%2=1 → toe a P=1 →
    jCount a c P%2=1 → Good a c P
end
end EdgePass
