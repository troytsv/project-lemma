import DuoPassPositive
namespace Screen.DuoPass
open Interval Layers
noncomputable section
variable {a c r m i b j x y : Nat} {P Q W : Board}

set_option maxHeartbeats 1900000

def gapMove (a m i j x : Nat) :=
  if 4*a+m<x then 3*a+1
  else if 4*a<x then 3*a+m+i
  else if 3*a+m≤x then 4*a+1
  else if x≤3*a+i then
    (if (x-3*a)%2=1 then 4*a+1 else if j=m-1 then 4*a else 4*a-2)
  else if x<3*a+j then
    (if (x-3*a)%2=0 then 4*a+1 else if j=m-1 then 4*a-1 else 4*a-2)
  else if (x-3*a)%2=0 then 4*a else if x=3*a+m-1 then 4*a-1 else 4*a-2

def remains (a c i x : Nat) := ∃ z, 5*a+1≤z ∧ z<5*a+i ∧ ¬D a c x z

theorem gapStep (s : Params a c r m) (v : slot m i) (h : 4≤i) (u : i<j) (w : j<m)
    (p : puncture a c i j x) (g : remains a c i x) :
    cut a c (puncture a c i j) x (gapMove a m i j x) ∧
    ∀ y, 5*a+1≤y → y<5*a+i → D a c x y ∨ D a c (gapMove a m i j x) y := by
  have := s.length; have := s.cm; have := s.away
  unfold slot at v
  obtain ⟨z,l,t,f⟩ := g
  unfold D at f
  have r := p.1.1; have k := p.2; unfold D at k
  have b : 2*a≤gapMove a m i j x ∧ gapMove a m i j x<5*a ∧
      gapMove a m i j x≠4*a+i ∧ ¬D a c (3*a+j) (gapMove a m i j x) ∧
      ¬D a c x (gapMove a m i j x) := by
    unfold D gapMove; repeat' split
    all_goals omega
  refine ⟨⟨⟨⟨b.2.1,?_,b.2.2.1⟩,b.2.2.2.1⟩,b.2.2.2.2⟩,?_⟩
  · rw [show gapMove a m i j x=2*a+(gapMove a m i j x-2*a) by have := b.1; omega]
    exact fullAfter (complete s) (by omega) _
  intro y l u
  unfold D gapMove
  repeat' split
  all_goals omega

structure GapChecks (a c m i j : Nat) : Prop where
  base : Loss a c off (puncture a c i j)
  replies : ∀ x, puncture a c i j x → remains a c i x →
    Loss a c off (duo a c (puncture a c i j) x (gapMove a m i j x))

theorem gap (s : Params a c r m) (v : slot m i) (h : 4≤i) (u : i<j) (w : j<m)
    (k : GapChecks a c m i j) (l : 1≤b) (d : b<i) :
    Loss a c off (duo a c (loose a c i) (3*a+j) (5*a+b)) := by
  have := s.length; have := s.away
  rw [punctureShape s v u w l d]
  refine positive (fun x p => by have := p.1.1; omega) (by unfold slot at v; omega)
    (fun _ f => ⟨f.1,f.2.1⟩) (extraEven v l d) k.base ?_
  intro x p g
  have r := gapStep s v h u w p g
  exact ⟨_,r.1,r.2,k.replies _ p g⟩

#print axioms gap

end
end Screen.DuoPass

