import ZeroPassLayer
namespace Screen.DuoPass.FifthHigh.Slant
open Interval Layers Current.Wide.Arch Current.Wide.Arch.Profile Current.Wide.Arch.CrestRead Current.Wide.Arch.CrestPass
open Screen.Coast Screen.Coast.Narrow
noncomputable section
variable {a c k n m i j r x y z t b s u v : Nat} {P Q W : Board}
set_option maxHeartbeats 3800000
set_option maxRecDepth 5000
def edges (g : Nat) : List (Joint × Nat) :=
 if g=0 then [(behindH,0),(Profile.pair,0),(dropD,1)]
 else [(Profile.first,1),(Profile.pair,1)]

def stops : List (Nat × Nat) :=
 [(0,1),(86,1),(98,1),(100,1),(110,1),(115,1),(119,1),(156,0),(157,0),(161,1),
  (162,0),(163,0),(181,1),(182,1),(183,1),(184,0),(185,0),(188,1),(189,0),(190,0),
  (371,1),(407,1),(409,1),(410,1),(440,1),(624,1),(625,0),(626,0),(633,1),(634,0),
  (635,0),(673,0),(674,0),(677,1),(678,0),(679,0),(682,1),(683,0),(684,0),(687,1),
  (688,0),(735,1),(736,1),(740,0),(741,0),(745,0),(746,1),(747,0),(771,0),(772,0),
  (775,0),(1160,1),(1162,0),(1163,0),(1171,0),(1197,0),(1198,0),(1213,0),(1214,0),
  (1216,1),(1222,0),(1258,0),(1259,0),(1267,0),(1521,0)]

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
    (a3 : (Profile.pair,1) ∈ edges z) : doneAt u v Profile.pair ⟨true,true,true⟩ s≠1 := by
  have d : (stops.all fun g => (edges g.2).all fun h => (edges h.2).all fun i =>
      if (Profile.pair,1) ∈ edges i.2 then doneAt h.1 i.1 Profile.pair ⟨true,true,true⟩ g.1 != 1 else true) = true :=
    by decide +kernel
  have h := List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp d _ a0) _ a1) _ a2
  simpa only [ite_eq_left a3,bne_iff_ne] using h

theorem follow (m : Nat) (f : Nat → Joint) (r : Nat → Nat)
    (l : f 1=Profile.pair) (g : r 0=1)
    (steps : ∀ z, z<3+2*m → (f (z+1),r z) ∈ edges (r (z+1)))
    (b : (s,r (3+2*m)) ∈ stops) : CrestRead.inside f ⟨true,true,true⟩ m s ≠ 1 := by
  induction m generalizing s with
  | zero =>
    rw [CrestRead.inside,l]
    apply endStep b (steps 2 (by omega)) (steps 1 (by omega))
    simpa only [Nat.zero_add,g,l] using steps 0 (by omega)
  | succ m ih =>
    rw [CrestRead.inside]
    exact ih (fun z h=>steps z (by omega))
      (hopStep b (steps (3+2*m+1) (by omega)) (steps (3+2*m) (by omega)))

theorem join (m : Nat) (f : Nat → Joint) (r : Nat → Nat)
    (l : f 1=Profile.pair) (g : r 0=1) (t : r (3+2*m+3)=0)
    (steps : ∀ z, z<3+2*m+3 → (f (z+1),r z) ∈ edges (r (z+1))) :
    CrestRead.inside f ⟨true,true,true⟩ m (header m f 6)≠1 := by
  have h := steps (3+2*m+2) (by omega)
  rw [t] at h
  exact follow m f r l g (fun z w=>steps z (by omega))
    (beginStep h (steps (3+2*m+1) (by omega)) (steps (3+2*m) (by omega)))

#print axioms join

end
end Screen.DuoPass.FifthHigh.Slant
