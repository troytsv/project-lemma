import EightQuietLastThin
import EightQuietLastStart
namespace Interval.Eight.Last
noncomputable section
open Quiet Cube
set_option maxHeartbeats 2900000
set_option maxRecDepth 18000
variable {a m n i j b d h l t w x y z r K W g u v : Nat} {P Q:Board} {B:Data} {J:Mark}

theorem law (lo:31≤a) (o:a%2=1) (hg:g=3 ∨ g=4) (rule:Law a J B)
    (tab:Table B g W K n) (thin:Thin a J W)
    (f:Front a 8 allPts 0 P) (u:∀ x,x<2*a-g→P x)
    (v:∀ i,7≤i→i<a-(2*g-3)→P (2*a+i)) :
    goodAt a 8 J P (a-1) ↔ g=4 ∧ lastGate a P := by
  have s:=setup lo o hg f u
  rcases tab.first (left a P) (right a P) (Jet.width _ _ _) (Jet.width _ _ _) (permit lo hg f u v) with
    ⟨ok,key⟩|⟨no,w,t⟩
  · exact iff_of_true ⟨u _ (by omega),solved lo o rule thin tab _ s key⟩ ok
  refine iff_of_false (fun h=>reply lo rule thin s t ?_ (fun _ _=>solved lo o rule thin tab) h.2) no
  intro
  rw [popfull (by intro i l r;exact ⟨u i (by omega),by unfold D;omega⟩)];omega

theorem first (lo:31≤a) (o:a%2=1) (rock:RockPass a 3) (f:Front a 8 allPts 0 P)
    (u:∀ x,x<2*a-3→P x) (v:∀ i,7≤i→i<a-3→P (2*a+i)) :
    ¬goodAt a 8 (Interval.Eight.Head.trigger a) P (a-1) := by
  have q:Thin a (Regular.mark a 3) First.lookup:=bridge lo o (.inl ⟨rfl,rfl⟩) rock firstOK
  exact fun h=>by have z:=(law lo o (.inl rfl) (headLaw lo) First.table q f u v).mp h;omega

theorem later (lo:31≤a) (o:a%2=1) (rock:RockPass a 4) (f:Front a 8 allPts 0 P)
    (u:∀ x,x<2*a-4→P x) (v:∀ i,7≤i→i<a-5→P (2*a+i)) :
    goodAt a 8 (Interval.Eight.Next.gTrig a) P (a-1) ↔ lastGate a P := by
  have q:Thin a (Regular.mark a 4) Later.lookup:=bridge lo o (.inr ⟨rfl,rfl⟩) rock laterOK
  exact (law lo o (.inr rfl) (nextLaw lo) Later.table q f u v).trans (and_iff_right rfl)
#print axioms first
#print axioms later
end
end Interval.Eight.Last

