import EightHeadNextLaw
import EightEnd
namespace Interval.Eight.Next
open Rim
noncomputable section
variable {a b i j l n u x y z e m r t : Nat} {P Q : Board}
set_option maxHeartbeats 1600000

open Cube

theorem midOutcome (lo:31≤a) (s:Stage a P)
    (l:7≤x) (r:x<a-15) (p:P x) :
    Loss a 8 (Fedge a) (cut a 8 P x) ↔
      pop P 0 a%2=1 ∧ pop P a (a+6)%2=0 ∧ pop (cut a 8 P x) (2*a) (2*a+6)%2=0 := by
  have g:pop (cut a 8 P x) a (2*a)=pop P a (a+6):=by
    rw [Rim.popAdd _ (j:=a+6) (by omega) (by omega),cPop (by omega) (by omega)]
    rw [pop0 (l:=a+6) (by
      intro z i j q
      have d:=q.2;unfold D at d
      exact s.gap z i (by omega) q.1),Nat.add_zero]
  have d:=dPop (a:=a) (c:=8) (by omega) (Nat.zero_le _) (by omega:x<a) p
  rw [shelf lo (Stage.cut lo s (by omega)).f (by
        intro z q
        have :=s.cap z q.1
        have k:=q.2
        unfold D at k;omega),and_iff_right (Stage.quiet lo (Stage.cut lo s (by omega))),g]
  omega

theorem edgeOutcome (lo:31≤a) (odd:a%2=1) (s:Stage a P)
    (l:a-8≤x) (r:x<a-2) :
    goodAt a 8 (Fedge a) P x ↔ x=a-6 ∧ pop P 0 a%2=1 ∧
      (pop P a (a+6)+east a P+bit P (a+(a-7)))%2=0 := by
  have p:=s.full x l r
  have d:=dPop (a:=a) (c:=8) (by omega) (Nat.zero_le _) (by omega:x<a) p
  rw [goodAt,and_iff_right p]
  by_cases b:x=a-6
  · subst x
    have g:pop (cut a 8 P (a-6)) a (2*a)=pop P a (a+6)+east a P+bit P (a+(a-7)):=by
      unfold east
      rw [Rim.popAdd _ (j:=a+(a-7)+1) (by omega) (by omega),
        cPop (by omega) (by omega),pop0 (l:=a+(a-7)+1) (by
          intro z i j h;have :=h.2;unfold D at this;omega),Nat.add_zero,pop,ite_eq_left (by omega),
        Rim.popAdd _ (l:=a) (j:=a+6) (by omega) (by omega),
        Rim.popAdd _ (l:=a+6) (j:=a+(a-16)) (by omega) (by omega),pop0 s.gap,Nat.zero_add]
    rw [removed lo odd (s.f.cutAt (Nat.zero_le _)) (by
          intro z q;have:=s.cap _ q.1;have k:=q.2;unfold D at k;omega) (by
          intro z i j;rw [cut,and_iff_right (s.full z i j)];unfold D;omega),g]
    omega
  have c:=dPop (a:=a) (c:=8) (by omega) l r p
  rw [popfull s.full] at c
  exact iff_of_false (fun h=> (recursion.mp h).1 ⟨by omega,.inl
    ⟨s.full _ (by omega) (by omega),by unfold D;omega⟩⟩) (fun h=>b h.1)
end
end Interval.Eight.Next
