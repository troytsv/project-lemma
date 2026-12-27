import CoastPassUniversal
namespace Screen.Coast.Narrow
open Interval Layers Current.Wide.Arch
open Current.Wide.Arch.Profile Current.Wide.Arch.CrestRead Current.Wide.Arch.CrestPass
noncomputable section
variable {a c k n i j r x y z t b s : Nat} {P Q W : Board}
set_option maxHeartbeats 3000000
set_option maxRecDepth 4000

def orbit (h : Bool) : List (Nat × Nat) :=
 if h then
  [(193,1),(194,0),(195,0),(196,1),(197,0),(198,1),(199,1),(200,0),
   (215,0),(216,1),(773,0),(774,1)]
 else
  [(171,1),(172,0),(174,0),(175,1),(176,0),(177,1),(178,1),(179,0),
   (205,1),(206,0),(211,0),(212,1),(214,1),(217,0),(631,1),(653,0),
   (660,0),(689,1),(690,0),(691,0),(692,1),(727,0),(729,1),(730,0),(731,1),(790,1)]

theorem openOrbit {u v w : Joint}
    (h : (s,b) ∈ rim) (hu : u ∈ glyphs) (hv : v ∈ glyphs) (hw : w ∈ glyphs) :
    (openAt u v w s,(b + space u.q + gap v + gap w)%2) ∈ orbit u.h := by
  have d : (rim.all fun p => glyphs.all fun u => glyphs.all fun v =>
    glyphs.all fun w => decide ((openAt u v w p.1,(p.2+space u.q+gap v+gap w)%2) ∈ orbit u.h)) = true :=
      by decide +kernel
  have g := List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp
    (List.all_eq_true.mp d _ h) _ hu) _ hv) _ hw
  exact of_decide_eq_true g

theorem nextOrbit {u v : Joint} {h : Bool}
    (p : (s,(x+gap v+gap u)%2) ∈ orbit h) (hu : u ∈ glyphs) (hv : v ∈ glyphs) :
    (stride u v s,x%2) ∈ orbit h := by
  have d : ((orbit h).all fun p => glyphs.all fun u => glyphs.all fun v =>
    decide ((stride u v p.1,(p.2+gap u+gap v)%2) ∈ orbit h)) = true :=
      by cases h <;> decide +kernel
  have g := List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp d _ p) _ hu) _ hv
  rw [show ((x+gap v+gap u)%2+gap u+gap v)%2=x%2 by omega] at g
  exact of_decide_eq_true g

theorem closeOrbit {u v w : Joint} {h z : Bool}
    (p : (s,(space h+space z+gap w+gap v+gap u)%2) ∈ orbit h)
    (hu : u ∈ glyphs) (hv : v ∈ glyphs) (hw : w ∈ glyphs) (e : w.q=true ∨ z=h) :
    doneAt u v w ⟨true,true,z⟩ s = 1 := by
  have d : ((orbit h).all fun p => glyphs.all fun u => glyphs.all fun v =>
    glyphs.all fun w =>
      if (w.q=true ∨ z=h) ∧ (space h+space z+gap w+gap v+gap u)%2=p.2 then
        doneAt u v w ⟨true,true,z⟩ p.1 == 1 else true) = true := by
    cases h <;> cases z <;> decide +kernel
  have g := List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp
    (List.all_eq_true.mp d _ p) _ hu) _ hv) _ hw
  rw [ite_eq_left ⟨e,rfl⟩,beq_iff_eq] at g
  exact g

#print axioms closeOrbit
end
end Screen.Coast.Narrow
