import FanFifthEReturn
import EdgeFifthShift
namespace Screen.DuoPass.FanFifth
open Interval Current.Wide.Arch
noncomputable section
variable {a c r m i j k u v x y : Nat} {P Q : Board}

open Coast
set_option maxHeartbeats 2300000
set_option maxRecDepth 5000

open Current.Wide.Arch.Profile Current.Wide.Arch.CrestRead Current.Wide.Arch.CrestPass
open EdgeFifth.Solo
open FifthHigh FifthHigh.ZeroRead
open Middle
namespace Ends
theorem returns (s : Layers.Params a c r m) (h:10≤m) (w:3*m≤r)
    (sh : Shear a c (a-c) m) (b : Late a c (a-c) m) (e : Early a c m)
    (i : Nat) (g : i=m-1 ∨ i=m-2) :
    Lower a c m (upon a c (endShape a m i)) (endMove a m i) := by
  have sz:=Coast.bounds s h w
  have :=s.cm;have :=s.away;have :=s.length
  have o (z) (l:4*a<z) : upon a c (endShape a m i) z ↔ endShape a m i z :=
    and_iff_left (Opening.phys sz (by omega))
  have m' : Mount a c m i (upon a c (endShape a m i)) := by
    refine ⟨g,frontRoom sz.region (by omega) (endClosed s h g).valid,?_,?_⟩
    · intro z l u;rw [o _ l];unfold endShape;omega
    intro z p;have :=p.1;unfold endShape at this;omega
  refine ⟨m'.exits sz,?_⟩
  intro x l p cap
  rw [dropClip cap]
  by_cases u:x<6*a
  · exact m'.play sz sh b e (fun _=>(o _ (by omega)).mpr (by unfold endShape;omega)) x l u p cap
  exact m'.high sz sh b e (by omega) (m'.top _ p) cap

#print axioms returns
end Ends
end
end Screen.DuoPass.FanFifth
