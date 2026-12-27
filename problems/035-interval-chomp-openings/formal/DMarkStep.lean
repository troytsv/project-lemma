import CAlarm
import CWatchOK
namespace Current.Lens
open Interval Watch
noncomputable section
variable {i j k n q u v w x y z h b g r : Nat} {P Q : Pos}

/-- A letter either updates a prefix quantity or reads one or two positions of
    the fan word. In a regular W column it reads X first, then W. -/
inductive Action where
  | skip | left
  | neg (op t : Nat)
  | edge (t d : Nat)
  | fork (t : Nat)
  | middle (x w : Nat)
  | head (t d : Nat)
  | foot (t : Nat)

def Action.fresh : Action → Bool
  | .middle .. => true
  | _ => false
def Action.idle : Action → Bool
  | .skip => true
  | _ => false
def Action.par (a : Action) (b : Bool) (o : Bool) :=
  match a with
  | .left => o != b
  | _ => o

def Action.ring (a : Action) (b : Bool) (q : Nat) :=
  match a with
  | .neg op _ => Bell.pulse op b q
  | .middle .. => Bell.pulse 3 b (Bell.pulse 2 true q)
  | _ => q

theorem Action.already (a : Action) (b : Bool) : a.ring b 8=8 := by
  cases a <;> rfl

def Action.shift (a : Action) (b : Bool) (m u : Nat) : Nat :=
  match a with
  | .skip | .left => u
  | .neg _ t | .fork t => hop t b u
  | .edge t d => hop d true (hop t b u)
  | .middle t d => hop d (b && (m==0)) (hop t (m !=1) u)
  | .head t d => hop d true (hop t (b && (m==0)) u)
  | .foot t => hop t (b && (m !=0)) u

structure Letter where
  a : Action
  b : Bool
abbrev Script := List Letter

def offer (a : Action) (b : Bool) (l : Script) : Script :=
  if a.idle then l else ⟨a,b⟩::l

def finish (t : Nat) (o : Bool) : Script → Nat → Nat
  | [],u => hop t o u
  | y::l,u => finish t o l (y.a.shift y.b 2 u)

def root (t : Nat) : Script → Nat → Bool → Nat → Prop
  | [],q,_,_ => q=8
  | y::l,q,o,u => (y.a.fresh=true ∧ finish t o l (y.a.shift y.b 1 u)=1) ∨
        root t l (y.a.ring y.b q) (y.a.par y.b o) (y.a.shift y.b 0 u)

theorem hit (t : Nat) (l : Script) (o : Bool) (u : Nat) : root t l 8 o u := by
  induction l generalizing o u with
  | nil => rfl
  | cons y l ih => rw [root,y.a.already];exact .inr (ih _ _)

theorem unfoldFinish {a : Action} {l : Script} {o b : Bool} {t : Nat} :
    finish t o (offer a b l) u=finish t o l (a.shift b 2 u) := by
  cases a <;> rfl

theorem unfoldRoot {a : Action} {l : Script} {o b : Bool} {t : Nat} :
    root t (offer a b l) q o u ↔
    (a.fresh=true ∧ finish t o l (a.shift b 1 u)=1) ∨
        root t l (a.ring b q) (a.par b o) (a.shift b 0 u) := by
  cases a
  · simp [offer,Action.idle,Action.fresh,Action.ring,Action.par,Action.shift]
  all_goals rfl

end
end Current.Lens

