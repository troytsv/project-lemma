import CoastPassScreen
namespace Screen.Coast.Narrow
open Interval Layers Current.Wide.Arch
open Current.Wide.Arch.Profile Current.Wide.Arch.CrestRead Current.Wide.Arch.CrestPass
noncomputable section
variable {a c k n i j r x y z t b s : Nat} {P Q W : Board}
set_option maxHeartbeats 3000000
set_option maxRecDepth 4000

def runSet (z : Bool) : List (Nat × Nat) :=
 if z then
   [(193,1),(194,0),(194,2),(195,0),(195,2),(196,1),(196,3),(197,0),(197,2),
    (198,1),(198,3),(199,1),(199,3),(200,0),(200,2),(200,4),(215,0),(215,2),
    (216,1),(216,3),(773,0),(773,2),(774,1)]
 else
   [(171,1),(172,0),(172,2),(174,0),(174,2),(175,1),(175,3),(176,0),(176,2),
    (177,1),(177,3),(178,1),(178,3),(179,0),(179,2),(179,4),(206,0),(206,2),
    (211,0),(212,1),(214,1),(217,0),(689,1),(690,0),(690,2),(691,0),(691,2),
    (692,1),(692,3),(730,0),(730,2),(731,1),(731,3)]

theorem launch : (rim.all fun p => glyphs.all fun u => glyphs.all fun v =>
    glyphs.all fun w => [2,4].all fun d =>
      let h := p.2 + space u.q + gap v + gap w
      if h ≤ d then decide ((openAt u v w p.1,d-h) ∈ runSet u.h) else true) = true :=
  by decide +kernel

theorem more (z : Bool) : ((runSet z).all fun p => glyphs.all fun u => glyphs.all fun v =>
    if gap u + gap v ≤ p.2 then
      decide ((stride u v p.1,p.2-(gap u+gap v)) ∈ runSet z)
    else true) = true := by cases z <;> decide +kernel

theorem done (z : Bool) : ((runSet z).all fun p => glyphs.all fun u => glyphs.all fun v =>
    glyphs.all fun w =>
      if gap u + gap v + gap w = p.2 then doneAt u v w ⟨true,true,z⟩ p.1 == 1
      else true) = true := by cases z <;> decide +kernel

theorem land {u v w : Joint}
    (h : (s,b) ∈ rim) (hu : u ∈ glyphs) (hv : v ∈ glyphs) (hw : w ∈ glyphs)
    (d : b + space u.q + gap v + gap w + x ∈ ([2,4] : List Nat)) :
    (openAt u v w s,x) ∈ runSet u.h := by
  have t := List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp
    (List.all_eq_true.mp (List.all_eq_true.mp launch _ h) _ hu) _ hv) _ hw) _ d
  simp only [ite_eq_left (Nat.le_add_right _ _), decide_eq_true_eq,
    Nat.add_sub_cancel_left] at t
  exact t

theorem go {u v : Joint} {z : Bool}
    (h : (s,x + (gap u + gap v)) ∈ runSet z) (hu : u ∈ glyphs) (hv : v ∈ glyphs) :
    (stride u v s,x) ∈ runSet z := by
  have t := List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp
    (more z) _ h) _ hu) _ hv
  simpa only [ite_eq_left (Nat.le_add_left _ _),decide_eq_true_eq,Nat.add_sub_cancel] using t

theorem hit {u v w : Joint} {z : Bool}
    (h : (s,gap u + gap v + gap w) ∈ runSet z)
    (hu : u ∈ glyphs) (hv : v ∈ glyphs) (hw : w ∈ glyphs) :
    doneAt u v w ⟨true,true,z⟩ s = 1 := by
  have t := List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp
    (List.all_eq_true.mp (done z) _ h) _ hu) _ hv) _ hw
  simpa only [↓reduceIte,beq_iff_eq] using t

#print axioms land
#print axioms go
#print axioms hit
end
end Screen.Coast.Narrow
