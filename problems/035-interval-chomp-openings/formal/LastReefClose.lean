import LastReefLaw
import LastCutPhysical
import Onset
namespace EvenG.LastFront.Reef
open Interval Layers EvenH
noncomputable section
variable {a c k n m i j r x y z t b u v : Nat} {P Q W : Board}
set_option maxHeartbeats 1800000
set_option maxRecDepth 5000

theorem cutAt (lo:8≤c) (o:c%2=0) (q:a+4=4*c) :
    Silent a c (Physical.Board a c) (13*a+1-2*c) := by
  have e:Edge a c (c-1):=⟨by omega,by omega,by omega,by omega⟩
  rw [show 13*a+1-2*c=13*a-2*c+1 by omega]
  exact LastFront.silent e (fun {_ _}=>pMove e) (four e)

theorem low (lo:8≤c) (o:c%2=0) : Onset.low c (4*c-4) :=
  fun _ g _=>cutAt lo o (by omega) _ g

open JournalSix
theorem loses (lo:8≤c) (o:c%2=0) (q:a+4=4*c) :
    Wins a c .B (S a c) ∧ ¬∃ x,Physical.start a c x := by
  have v:=Onset.previous (by omega) o (a:=a) q (by rw [show a=4*c-4 by omega];exact low lo o)
  exact ⟨v.1,v.2.2⟩

#print axioms cutAt
#print axioms low
#print axioms loses
end
end EvenG.LastFront.Reef
