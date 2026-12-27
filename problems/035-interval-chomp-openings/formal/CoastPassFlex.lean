import DuoPassGap

namespace Screen.DuoPass
open Interval Layers
noncomputable section
variable {a c k n i j x y b r t : Nat} {P Q : Board}
set_option maxHeartbeats 2500000
set_option maxRecDepth 5000

def flexMove (a n i j x : Nat) :=
  if 3*a+j<x ∧ x<3*a+n ∧ (x-3*a)%2=0 then 4*a+1 else gapMove a n i j x

def Flex (a c n i j : Nat) :=
  ∀ x, puncture a c i j x → remains a c i x →
    Loss a c off (duo a c (puncture a c i j) x (flexMove a n i j x))

theorem flexStep (s : Params a c r n) (v : Screen.slot n i) (h : 4≤i) (u : i<j) (w : j<n)
    (p : puncture a c i j x) (g : remains a c i x) :
    cut a c (puncture a c i j) x (flexMove a n i j x) ∧
    ∀ y, 5*a+1≤y → y<5*a+i → D a c x y ∨ D a c (flexMove a n i j x) y := by
  have :=s.length;have :=s.cm;have :=s.away
  unfold flexMove;split
  · refine ⟨⟨⟨⟨by omega,?_,by omega⟩,by unfold D;omega⟩,by unfold D;omega⟩,?_⟩
    · rw [show 4*a+1=2*a+(2*a+1) by omega];exact fullAfter (complete s) (by omega) _
    intro y l u;right;unfold D;omega
  exact gapStep s v h u w p g

theorem flexGap (s : Params a c r n) (v : Screen.slot n i) (h : 4≤i) (u : i<j) (w : j<n)
    (base : Loss a c off (puncture a c i j)) (k : Flex a c n i j) (l : 1≤b) (d : b<i) :
    Loss a c off (duo a c (loose a c i) (3*a+j) (5*a+b)) := by
  have := s.length; have := s.away
  rw [punctureShape s v u w l d]
  refine positive (fun x p => by have := p.1.1; omega) (by unfold Screen.slot at v; omega)
    (fun _ f => ⟨f.1,f.2.1⟩) (extraEven v l d) base ?_
  intro x p g
  have r := flexStep s v h u w p g
  exact ⟨_,r.1,r.2,k _ p g⟩

#print axioms flexGap
end
end Screen.DuoPass
