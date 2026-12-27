import EightQuietRearStart
namespace Interval.Eight.Rear
noncomputable section
open Quiet
set_option maxHeartbeats 3000000
set_option maxRecDepth 14000
variable {a m n i j b d h l t w x y z r K : Nat} {P Q:Board} {B:Data} {J:Mark}

theorem before (lo:31≤a) (o:a%2=1) (law:Law a J B) (tab:Table B K n)
    (full:∀ x,x<a+14→P x) (frozen:∀ i,7≤i→i<14→P (2*a+i))
    (l:6≤y) (h:y<14) : Loss a 8 J (cut a 8 P y) ↔ rear a P y := by
  have s:=init lo o full frozen l h
  have q:Jet.digits P (2*a-1) 8<256:=Jet.width _ _ _
  obtain ⟨w,v⟩:=tab.2 y l h _ q
  unfold verdict at v
  dsimp only at v
  unfold rear
  split at v
  · next ok=> exact iff_of_true (solved s lo law tab (atKnown v)) ok
  next no=>
    refine iff_of_false ?_ no
    intro old
    rcases answerEntry v with lit|⟨i,b,p,d⟩
    · have many : 3≤pop (cut a 8 P y) 6 (a-16) := by
        apply Nat.le_trans _ (monoPop _ (show 10≤a-16 by omega))
        by_cases r:y<10
        · have drop:=popDrop (Q:=cut a 8 P y) l r (full _ (by omega)) (by
            intro i z t;rw [cut];apply and_congr_right;intro;unfold D;omega)
          rw [popfull (P:=P) (l:=6) (r:=10) (by intro i z t;exact full i (by omega))] at drop;omega
        rw [popfull (by intro i z t;exact ⟨full _ (by omega),by unfold D;omega⟩)];decide
      exact (recursion.mp old).1 ((law.mark s.view many).mpr lit)
    obtain ⟨x,px,t⟩:=s.choose b p
    exact (recursion.mp old).2 ⟨x,px,solved (s.step lo b t px) lo law tab d⟩

#print axioms before
end
end Interval.Eight.Rear

