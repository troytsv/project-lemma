import TinyEightLater
import EightQuietNext

namespace Interval.Eight.Regular
variable {a g j y : Nat} {P : Board}

theorem bottom (lo:31≤a) (o:a%2=1) (b:Calm a g j P) (u:y<a) (p:P y) :
    Play a 8 (mark a g) true (cut a 8 P y) := by
  have l:=b.start
  have r:=b.stop
  have h:=b.mode
  have e:=(b.row _ u).mp p
  have n:=b.toBase
  by_cases t:y=0
  · exact flash lo n (.inr t) (Or.inl t)
  by_cases q:y=2 ∨ y=3
  · unfold mark;split
    · exact Quiet.narrow lo o l (by omega) q b.row b.stopU b.gone b.guard
    exact Quiet.narrowG lo o l (by omega) q b.row b.stopU b.gone
  have cap : ∀ x,P x → x<a+j ∨ 2*a+(j-7)≤x ∧ x<2*a+j := fun x s=>.inl (b.stopU x s)
  by_cases i:y=1
  · subst y
    exact (reply lo o n (y:=1) (z:=4) (d:=0) (by unfold fit;omega) cap
      (.inr ⟨b.gone,rfl,by omega⟩)).1
  by_cases z:y≤a-6
  · exact (reply lo o n (y:=1) (z:=y) (d:=0) (by unfold fit;omega) cap
      (.inr ⟨b.gone,rfl,z⟩)).2
  exact later lo o b (by omega) u p

theorem quiet (lo:31≤a) (o:a%2=1) (pair:Pairing a) (b:Calm a g j P) :
    Loss a 8 (mark a g) P := by
  induction s:pop P a (a+j) using Nat.strongRecOn generalizing P with
  | ind k ih =>
    refine .all (clear lo b.toBase (.inr b.gone)) ?_
    intro x p
    by_cases t:x<a
    · exact bottom lo o b t p
    obtain ⟨y,v,f⟩:=pair b (by omega) p
    refine .pick v ?_
    have d:=popDrop (Q:=cut a 8 P x) (show a≤x by omega) (b.stopU _ p) p (by
      intro i l r;rw [cut];apply and_congr_right;intro _;unfold D;have:=b.stop;omega)
    have w: a≤y := by
      apply Nat.le_of_not_gt;intro h
      have e:=(b.row _ h).mp v.1
      exact ((f.row _ h).mpr e).2 (.inl rfl)
    have r:=popDrop (Q:=duo a 8 P x y) w (b.stopU _ v.1) v (by
      intro i l r;rw [duo,cut];apply and_congr_right;intro _;unfold D;have:=b.stop;omega)
    exact ih (pop (duo a 8 P x y) a (a+j)) (by omega) f rfl
#print axioms quiet
end Interval.Eight.Regular
