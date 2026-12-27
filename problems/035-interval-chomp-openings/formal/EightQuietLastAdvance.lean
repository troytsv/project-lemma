import EightQuietLastSeats
import EightQuietLastSpecial
import EightQuietLastFirstWide
import EightQuietLastLaterWide
namespace Interval.Eight.Last
noncomputable section
open Quiet Cube
set_option maxHeartbeats 2900000
set_option maxRecDepth 18000
variable {a m n i j b d h l t w x y z r K W g u v : Nat} {P Q:Board} {B:Data} {J:Mark}

theorem edge (lo:31≤a) (o:a%2=1) (law:Law a (Regular.mark a g) B)
    (tab:Alt B g W K n) (w:Wide B g W K n) (thin:Thin a (Regular.mark a g) W)
    (f:Front a 8 allPts 0 P) (u:∀ x,x<2*a-7→P x)
    (v:wideOk g (left a P) (right a P)) :
    goodAt a 8 (Regular.mark a g) P (a-1) ↔ wideWin g (left a P) (right a P) := by
  have s:=edgeSetup lo o f u
  rcases w (left a P) (right a P) (Jet.width _ _ _) v with ⟨ok,key⟩|⟨no,_,t⟩
  · exact iff_of_true ⟨u _ (by omega),altSolved lo o law thin tab _ s key⟩ ok
  refine iff_of_false (fun h=>reply lo law thin s t ?_ (fun _ _=>altSolved lo o law thin tab) h.2) no
  intro
  rw [popfull (by intro i l r;exact ⟨u i (by omega),by unfold D;omega⟩)];omega

theorem advanced (lo:31≤a) (o:a%2=1) (hg:g=3∨g=4) (rock:RockPass a g)
    (front:Front a 8 allPts 0 P)
    (dy:y=a-4 ∧ g=3 ∨ y=a-6)
    (full:∀ z,z<2*a-(2*g-3)→(P z↔z≠a+y))
    (mid:∀ i,7≤i → i<y-1 → P (2*a+i))
    (endpt:y<a-(2*g-3)-1 → P (2*a+(y-1)))
    (gone:∀ i,y≤i → i<a → ¬P (2*a+i)) :
    goodAt a 8 (Regular.mark a g) P (a-1) ↔ g=4 ∧
       (left a P=9 ∨ left a P=17 ∨ left a P=29) ∧ right a P=3 := by
  have u:∀x,x<2*a-7→P x:=fun x h=>(full x (by omega)).mpr (by omega)
  have v:=edgePermit lo hg dy full mid endpt gone
  rcases hg with rfl|rfl
  · have t:Thin a (Regular.mark a 3) First.lookup:=bridge lo o (.inl ⟨rfl,rfl⟩) rock firstOK
    exact edge (g:=3) lo o (headLaw lo) FirstWide.table FirstWide.wide t front u v
  have t:Thin a (Regular.mark a 4) Later.lookup:=bridge lo o (.inr ⟨rfl,rfl⟩) rock laterOK
  exact edge (g:=4) lo o (nextLaw lo) LaterWide.table LaterWide.wide t front u v
#print axioms advanced

end
end Interval.Eight.Last
