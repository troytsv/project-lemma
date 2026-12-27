import ArchUpperMiddle
namespace Current.Wide.Arch
open Interval Watch
noncomputable section
variable {a c k n i j r h g m u t x y b : Nat} {P Q : Pos}
namespace Lens
open Profile CapeRead Relay Cape Mast
set_option maxHeartbeats 1800000
/-- A suffix above the first missing D cell, read in descending order. -/
inductive Ends where
  | empty
  | part (par lo hi : Bool)
  deriving DecidableEq, BEq, ReflBEq, LawfulBEq

def Ends.push (o : Bool) : Ends → Ends
  | .empty => .part true o o
  | .part p _ h => .part (!p) o h

def Ends.wins : Ends → Bool
  | .part p l h => p && l && h
  | .empty => false

inductive Tag where
  | up (v : Ends)
  | down (hit : Bool)
  | early
  | late
  deriving DecidableEq, BEq, ReflBEq, LawfulBEq
abbrev Codes := List (Nat × Tag)
def ways (o top : Bool) : Tag → List (Joint × Tag)
  | .up t => [(crown false,.up t),(crown true,.up (t.push o))] ++
             (if o then [] else [(cutD,.down t.wins)])
  | .down v => [(stem true,.down v)]
  | .early => if top then [(lastN,.early)] else
             [(crown false,.early),(crown true,.early)] ++ (if o then [] else [(cutD,.late)])
  | .late => [(stem true,.late)]

def step (f : Act4) (o top : Bool) (X Y : Codes) :=
  X.all fun u=> (ways o top u.2).all fun w=> Y.contains (f u.1 w.1,w.2)

def Push (f : Act4) (o top : Bool) (X Y : Codes) : Prop :=
  ∀ {t : Nat} {r z : Tag} {p : Joint}, (t,r)∈X → (p,z)∈ways o top r → (f t p,z)∈Y
theorem tested {f : Act4} {o top : Bool} {X Y : Codes} (e : step f o top X Y=true) :
    Push f o top X Y := by
  intro t r z p u w
  exact List.contains_iff_mem.mp (List.all_eq_true.mp (List.all_eq_true.mp e _ u) _ w)
def final (t : Nat) (m : Bool) := out ⟨t,false,false⟩ true m
def done (X : Codes) :=
  X.all fun u=>match u.2 with
    | .down z => (final u.1 false==1)==z
    | .late => !(final u.1 true==1)
    | _ => true
#print axioms tested
end Lens
end
end Current.Wide.Arch

