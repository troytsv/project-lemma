import CrestPassMidStop
import FanFifthRowsFork
namespace Screen.DuoPass.Middle
open Interval Layers Current.Wide.Arch Current.Wide.Arch.CrestPass Screen.Coast
noncomputable section
variable {a c k m i j x y z u v : Nat} {P Q : Board}
set_option maxRecDepth 5000
set_option maxHeartbeats 1900000
theorem Path.solve (s : Bounds a c k m) (h : Path a c k m j P) (d:ForkLaw a c k m) :
    Lower a c m P (midMove a m j) := by
  have :=s.sum;have :=s.offset;have :=s.l;have :=s.w;have :=s.e
  have :=h.l;have :=h.u
  have r:=h.ridge s
  constructor
  · intro x v
    unfold windows at v
    have p:=h.f.haveAt x (by omega) (by omega)
    rw [dropClip (by intro z q;have :=q.2;unfold D at this;omega)]
    by_cases b:x=4*a
    · subst x;exact fun w=>((h.root s (x:=4*a+m) (by omega) (by omega) (by omega)).flip
        (by unfold D;omega)).reject ⟨p,w⟩
    exact fun w=>(h.draw s).front s d x (by omega) ⟨p,w⟩
  intro x l p cap
  rw [dropClip cap]
  have t:=(h.shape x (by omega)).mp p;unfold middle at t
  unfold midMove
  split
  · subst x;exact (r.wet s (h.tail s (by omega) (by omega))).2.2
  split
  · exact Final.loss s (early s d) (high s d) (h.lane s (by omega) (by omega) p)
  split
  · subst x;exact (h.bank s).loss s d
  split
  · exact (h.root s (by omega) (by omega) (by omega)).2.2
  split
  · subst x;exact (h.solid s).loss s d
  split
  · subst x;exact h.stop s
  split
  · rw [show x=6*a-1 by omega,Interval.swapped];exact (h.solid s).loss s d
  rw [show x=6*a+1 by omega,Interval.swapped]
  exact Final.loss s (early s d) (high s d) (h.lane s (by omega) (by omega) r.third)

theorem inner (s : Bounds a c k m) : ∀ j, 4≤j → j≤m-2 →
    Lower a c m (upon a c (middle a m j)) (midMove a m j) :=
  fun _ l u=>(path s l u).solve s (FanFifth.forkLaw s)

#print axioms Path.solve
#print axioms inner

end
end Screen.DuoPass.Middle
