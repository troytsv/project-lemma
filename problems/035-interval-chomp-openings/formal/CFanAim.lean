import CFanFlagEnd
import CFanRead
namespace Current.Fan
open Interval
noncomputable section
variable {a c p i j k n q u v w x y z h b : Nat} {P Q : Pos}

inductive Mode where
| full | x | wx | w | pick | e0 | e1 | e | r | done
deriving DecidableEq

open Mode

def modes := [full,Mode.x,wx,Mode.w,pick,e0,e1,e,r,done]
theorem modeMem (s : Mode) : s∈modes := by cases s <;> decide

structure Lead where
  e0 : Bool
  r0 : Bool
  e1 : Bool
  r1 : Bool
  e2 : Bool
  r2 : Bool
deriving DecidableEq

def starts : Mode → List Lead
  | .full => [⟨true,true,true,true,true,true⟩]
  | .pick => [⟨false,true,true,true,true,true⟩,⟨true,true,false,true,true,true⟩,
              ⟨true,true,true,true,false,true⟩]
  | .r => [⟨false,true,false,true,false,true⟩]
  | .done => [⟨false,false,true,true,true,true⟩,⟨false,true,false,true,false,false⟩]
  | _ => []

def red : Round := ⟨true,true,true,true,false⟩
def holeX : Round := ⟨false,false,false,true,true⟩
def afterX : Round := ⟨true,false,false,true,true⟩
def holeE : Round := ⟨true,true,false,true,false⟩
def drab (head : Bool) : Round := ⟨!head,false,false,true,false⟩
def holeR (head : Bool) : Round := ⟨!head,false,false,false,false⟩
deriving instance DecidableEq for Round

def links (head odd : Bool) : Mode → List (Round × Mode)
  | .full => [(red,full),(holeX,Mode.x),(holeE,pick)] ++ (if odd then [(drab false,wx)] else [])
  | .x => [(afterX,Mode.x)]
  | .wx => [(holeX,Mode.w)]
  | .w => [(afterX,Mode.w)]
  | .pick => [(red,pick)] ++ (if odd then [(holeX,e0)] else [])
  | .e0 => [(afterX,e1)]
  | .e1 => [(afterX,e)]
  | .e => [(afterX,e)]
  | .r => [(drab head,r),(holeR head,done)]
  | .done => [(drab head,done)]

def endings : Mode → List (Bool × Bool)
  | .full => [(false,true)]
  | .x => [(true,false)]
  | .w | .e | .done => [(true,true)]
  | _ => []

def launch (a p : Nat) (P : Pos) (s : Mode) :=
  P (a-3) ∧ P (a-3+1) ∧ P (a-3+2) ∧
    Lead.mk (present P (2*a-3)) (present P (p+1))
      (present P (2*a-3+1)) (present P (p+1+1))
      (present P (2*a-3+2)) (present P (p+1+2)) ∈ starts s

structure Pattern (a p : Nat) (P : Pos) (path : Nat → Mode) (outcome : Bool) : Prop where
  begin : launch a p P (path 0)
  step : ∀ i, i<p → (entry a p i P,path (i+1)) ∈
    links (decide (i=0)) (decide (i%2=1)) (path i)
  endPt : (present P p,outcome) ∈ endings (path p)

end
end Current.Fan
