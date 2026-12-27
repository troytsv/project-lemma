import CWin
import CFanAccept
namespace Current.Fan
open Interval
noncomputable section
variable {a c p i j k n q u v w x y z h b : Nat} {P Q : Pos}

theorem judge (size : p=4+2*n) (h : Legal a p P) :
    accepts (word a p n) 3 P ↔ Loss a (p+4) (EvenCut.earlier a (p+4)) P := by
  apply resolve (F:=verdict a p n) (S:=Legal a p) (b:=2*a+p) _ _ _ h
  · intro Q q x u
    have := q.inside _ u
    have := q.wide
    unfold ground at *
    omega
  · exact fun _ q x _=>q.cut x
  intro Q q
  rw [criterion size q.wide q.inside,badEq q size]
#print axioms judge

end
end Current.Fan
