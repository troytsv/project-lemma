import TiltNestPool
namespace Screen.DuoPass.FifthHigh
open Interval Layers Current.Wide.Arch
open Current.Wide.Arch.Profile Current.Wide.Arch.CrestRead Current.Wide.Arch.CrestPass
noncomputable section
namespace Croft
open UpperShelf
open Screen.Coast
variable {a c k m n r i j h g l t u v x y z b : Nat} {P Q R : Board}
set_option maxRecDepth 5000
set_option maxHeartbeats 300000



inductive Mode | base | low | high
deriving DecidableEq

def Mode.start : Mode → Nat
  | .base | .low => 7
  | .high => 16

def Mode.lowN : Mode → Nat
  | .low => 1
  | _ => 0

def Mode.highN : Mode → Nat
  | .high => 1
  | _ => 0

def Mode.body : Mode → Joint
  | .low => Profile.pair
  | _ => Profile.first

def Mode.states : Mode → List (Nat × Joint)
  | .base | .low => [(432,solid),(451,solid),(141,solid),(454,solid),
      (450,Profile.first),(140,Profile.first),(430,Profile.first),(431,Profile.first)]
  | .high => [(450,solid),(444,solid),(125,solid),(430,solid),
      (432,Profile.first),(124,Profile.first),(453,Profile.first),(454,Profile.first)]

theorem Mode.opening (d : Mode) :
    (crownBlock d.start d.body,d.lowN,d.highN)∈pool := by cases d <;> decide +kernel

theorem Mode.beginning (d : Mode) {p : Joint} (b : p∈[solid,Profile.first]) :
    (crownBlock d.start p,p) ∈ d.states := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at b;rcases b with rfl|rfl <;> cases d <;> decide +kernel

theorem Mode.exit (d : Mode) {p : Joint} (b : (x,p)∈d.states) :
    (stride p d.body x,d.lowN,d.highN)∈pool := by
  have ok : (d.states.all fun y=>decide ((stride y.2 d.body y.1,d.lowN,d.highN)∈pool))=true :=
    by cases d <;> decide +kernel
  have y := (List.all_eq_true.mp ok _ b)
  dsimp only at y
  exact of_decide_eq_true y

theorem Mode.next (d : Mode) {p q : Joint} (b : (x,p)∈d.states) (l : q∈[solid,Profile.first]) :
    (stride p q x,q) ∈ d.states := by
  have ok : (d.states.all fun y=>[solid,Profile.first].all fun q=>
    decide ((stride y.2 q y.1,q)∈d.states))=true := by cases d <;> decide +kernel
  have y := (List.all_eq_true.mp (List.all_eq_true.mp ok _ b) _ l)
  dsimp only at y
  exact of_decide_eq_true y


end Croft
end
end Screen.DuoPass.FifthHigh

