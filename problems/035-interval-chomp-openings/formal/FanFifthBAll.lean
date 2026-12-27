import FanFifthBHigh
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

theorem lateDone (s : Bounds a c k m) : Late a c k m := by
  have :=s.sum;have :=s.offset;have :=s.l;have :=s.w
  have :=s.e
  intro P f q
  have h:Dusk a c k m P:=⟨f,q⟩
  have d:=h.skin s
  refine Interval.recursion.mpr ⟨id,?_⟩
  rintro ⟨x,p,w⟩
  by_cases l:x<4*a-m
  · exact d.small s (forkLaw s) x l ⟨p,w⟩
  by_cases u:x<4*a-1
  · exact d.high s (by omega) u (.inl ((q _ (by omega)).mpr (by omega))) ⟨p,w⟩
  by_cases r:x≤4*a
  · obtain ⟨z,rfl⟩:=Nat.exists_eq_add_of_le (by omega : 3*a≤x)
    exact (h.endMove s (g:=z) (by omega)).reject ⟨p,w⟩
  have :=(q x (by omega)).mp p
  by_cases e:x=4*a+1
  · subst x;exact (h.back s (x:=5*a) (by omega) (by omega) ((q _ (by omega)).mpr (by omega))).reject ⟨p,w⟩
  by_cases v:x=4*a+4
  · subst x;exact h.four s ⟨p,w⟩
  by_cases g:x≤5*a
  · exact ((h.back s (by omega) g p).flip (by unfold D;omega)).reject ⟨p,w⟩
  have b : Middle.left a 4 P=1 := by
    refine popSingle (by omega) (by omega) d.head ?_
    intro z l u p;have :=(q z (by omega)).mp p;omega
  have e' : Middle.tail a k 4 P%2=1 := by
    unfold Middle.tail
    rw [popfull (by intro z l u;exact (q _ (by omega)).mpr (by omega))]
    omega
  rw [show x=5*a+1 by omega] at p w
  exact ((d.join s (forkLaw s) (by omega) (by omega) (by rw [b]) e').flip (by unfold D;omega)).reject ⟨p,w⟩
#print axioms lateDone
end Ends
end
end Screen.DuoPass.FanFifth
