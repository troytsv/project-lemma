import EightHeadRiverSeat
import EightHeadRiverWest
import EightHeadRiverEast
import TinyEightList
namespace Interval.Eight.River
open Quiet Rear
noncomputable section
set_option maxHeartbeats 3000000
set_option maxRecDepth 14000
variable {a m n i j b d h l t w x y z r K g q : Nat} {P Q:Board} {B:Data} {J:Mark}


theorem earlier (lo:31≤a) (o:a%2=1) (law:Law a J B) (tab:Proof g B K n)
    (f:Front a 8 allPts 0 P) (cap:∀ z,P z→z<2*a+5) (full:∀ i,i<a→P i)
    (l:7≤y) (u:y≤11) (v:∃j,y-7≤j∧j<5∧P (2*a+j)) :
    Loss a 8 J (cut a 8 P y) ↔ result g y (Jet.digits P a y) (Jet.digits P (2*a+(y-7)) (12-y)) := by
  have s:=observed lo o cap full l u
  obtain ⟨r,t,b,h,e,w⟩:=compress lo f l v
  obtain ⟨z,given⟩:=tab.2 y l u r t b h e
  rw [←w,verify] at given
  rw [result,←readWord P l u]
  split at given
  · next ok=>exact iff_of_true (play s lo law tab.1 (inBook given)) ok
  next no=>
    refine iff_of_false ?_ no
    intro old
    rcases entry given with lit|⟨i,b,p,d⟩
    · have many : 3≤pop (cut a 8 P y) 6 (a-16) := by
        apply Nat.le_trans _ (monoPop _ (show 10≤a-16 by omega))
        by_cases r:y<10
        · have drop:=popDrop (Q:=cut a 8 P y) (show 6≤y by omega) r (full _ (by omega)) (by
            intro i z t;rw [cut];apply and_congr_right;intro;unfold D;omega)
          rw [popfull (P:=P) (l:=6) (r:=10) (by intro i z t;exact full i (by omega))] at drop;omega
        rw [popfull (by intro i z t;exact ⟨full _ (by omega),by unfold D;omega⟩)];decide
      exact (recursion.mp old).1 ((law.mark s.view many).mpr lit)
    obtain ⟨x,px,t⟩:=s.choose b p
    exact (recursion.mp old).2 ⟨x,px,play (s.step lo b t px) lo law tab.1 d⟩

theorem early (lo:31≤a) (o:a%2=1) (hg:g=3∨g=4)
    (f:Front a 8 allPts 0 P) (cap:∀ z,P z→z<2*a+5) (full:∀ i,i<a→P i)
    (l:7≤y) (u:y≤11) (v:∃j,y-7≤j∧j<5∧P (2*a+j)) :
    Loss a 8 (Regular.mark a g) (cut a 8 P y) ↔
      result g y (Jet.digits P a y) (Jet.digits P (2*a+(y-7)) (12-y)) := by
  rcases hg with rfl|rfl
  · exact earlier lo o (headLaw lo) West.all f cap full l u v
  exact earlier lo o (nextLaw lo) East.all f cap full l u v

#print axioms early
end
end Interval.Eight.River

