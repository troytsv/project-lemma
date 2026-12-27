import CoastPassMatched
namespace Screen.Coast.Narrow
open Interval Layers Current.Wide.Arch
open Current.Wide.Arch.Profile Current.Wide.Arch.CrestRead Current.Wide.Arch.CrestPass
noncomputable section
variable {a c k n i j r x y z t b s : Nat} {P Q W : Board}
set_option maxHeartbeats 160000
set_option maxRecDepth 4000


def notch : Joint := ⟨true,true,false,false⟩

def edges (g : Nat) : List (Joint × Nat) :=
 match g with
 | 0 => [(pair,0),(lastN,1),(dropD,2)]
 | 1 => [(dropD,4)]
 | 2 => [(notch,4),(lastN,3)]
 | 3 => [(Profile.first,4),(pair,3)]
 | _ => [(Profile.first,3),(pair,4)]

def stops : List (Nat × Nat) :=
 [(340,3),(84,3),(80,3),(341,4),(81,4),(156,0),(66,3),(391,3),(410,2),(113,3),
  (101,4),(111,3),(108,4),(401,4),(64,4),(155,1),(88,4),(392,4),(330,4),(115,2),(318,3)]

theorem beginStep {u v w : Joint}
    (a0 : (u,x) ∈ edges 0) (a1 : (v,y) ∈ edges x) (a2 : (w,z) ∈ edges y) :
    (openAt u v w 6,z) ∈ stops := by
  have d : ((edges 0).all fun g => (edges g.2).all fun h => (edges h.2).all fun i =>
      decide ((openAt g.1 h.1 i.1 6,i.2) ∈ stops)) = true := by decide +kernel
  have h := List.all_eq_true.mp (List.all_eq_true.mp
    (List.all_eq_true.mp d _ a0) _ a1) _ a2
  exact of_decide_eq_true h

theorem hopStep {u v : Joint}
    (a0 : (s,x) ∈ stops) (a1 : (u,y) ∈ edges x) (a2 : (v,z) ∈ edges y) :
    (stride u v s,z) ∈ stops := by
  have d : (stops.all fun g => (edges g.2).all fun h => (edges h.2).all fun i =>
      decide ((stride h.1 i.1 g.1,i.2) ∈ stops)) = true := by decide +kernel
  have h := List.all_eq_true.mp (List.all_eq_true.mp
    (List.all_eq_true.mp d _ a0) _ a1) _ a2
  exact of_decide_eq_true h

theorem endStep {u v : Joint}
    (a0 : (s,x) ∈ stops) (a1 : (u,y) ∈ edges x) (a2 : (v,z) ∈ edges y)
    (a3 : (Profile.first,3) ∈ edges z) : doneAt u v Profile.first right s=1 := by
  have d : (stops.all fun g => (edges g.2).all fun h => (edges h.2).all fun i =>
      if (Profile.first,3) ∈ edges i.2 then doneAt h.1 i.1 Profile.first right g.1 == 1 else true) = true :=
    by decide +kernel
  have h := List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp d _ a0) _ a1) _ a2
  simpa only [ite_eq_left a3,beq_iff_eq] using h

theorem follow (m : Nat) (f : Nat → Joint) (r : Nat → Nat)
    (l : f 1=Profile.first) (g : r 0=3)
    (steps : ∀ z, z<3+2*m → (f (z+1),r z) ∈ edges (r (z+1)))
    (b : (s,r (3+2*m)) ∈ stops) : inside f right m s = 1 := by
  induction m generalizing s with
  | zero =>
    rw [inside,l]
    apply endStep b (steps 2 (by omega)) (steps 1 (by omega))
    rw [←g,←l]
    exact steps 0 (by omega)
  | succ m ih =>
    rw [inside]
    exact ih (fun z h=>steps z (by omega))
      (hopStep b (steps (3+2*m+1) (by omega)) (steps (3+2*m) (by omega)))

theorem join (m : Nat) (f : Nat → Joint) (r : Nat → Nat)
    (l : f 1=Profile.first) (g : r 0=3) (t : r (3+2*m+3)=0)
    (steps : ∀ z, z<3+2*m+3 → (f (z+1),r z) ∈ edges (r (z+1))) :
    inside f right m (header m f 6)=1 := by
  have h := steps (3+2*m+2) (by omega)
  rw [t] at h
  exact follow m f r l g (fun z w=>steps z (by omega))
    (beginStep h (steps (3+2*m+1) (by omega)) (steps (3+2*m) (by omega)))

#print axioms join
end
end Screen.Coast.Narrow
