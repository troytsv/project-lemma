import TinyEightLowJump
namespace Interval.Eight.Rock
open Cube
noncomputable section
variable {a g i j k l m n r x y z b d : Nat} {P Q : Board}
set_option maxHeartbeats 2000000
set_option maxRecDepth 120000


/-- When the rightmost missing label among 0,…,6 is i, every point
between i and a−7+i is forced while the final seven-slot band is live.
Six lower and seven upper coordinates suffice to follow all the moves. -/
theorem State.loss (hg:g=3 ∨ g=4) (s:State a i P z) :
    Loss a 8 (Regular.mark a g) P ↔ (answer g i).testBit z := by
  induction k:count P (2*a) using Nat.strongRecOn generalizing i P z with
  | ind k ih =>
    have lo:=s.lo
    have sub {x t u:Nat} (p:P x) (f:State a t (cut a 8 P x) u) :=
      ih _ (k ▸ dropSize a 8 p _ (by have :=s.cap x p;omega)) f rfl
    rw [rule hg s.limit s.small s.valid]
    split
    · exact s.empty hg (by assumption)
    have jumpEq (j:Nat) (l:i<j) (u:j≤6) :
        (jump g i j).testBit z ↔ goodAt a 8 (Regular.mark a g) P j := by
      by_cases v:z<2^(6+j)
      · exact s.jumpZero hg l u v
      have p:=s.middle j l (by omega)
      exact (s.jumpLive l u (by omega)).trans
        ((sub p (s.next l u (by omega))).symm.trans (and_iff_right p).symm)
    rw [recursion,show pos i (z%2^(i+6))=head i z from rfl,s.locked hg]
    constructor
    · rintro ⟨dark,none⟩
      refine ⟨?_,?_,?_⟩
      · rintro (mark|⟨x,_,_,w⟩|⟨j,_,w⟩)
        · exact dark mark
        · exact none ⟨x,w⟩
        exact none ⟨_,w⟩
      · rintro ⟨j,l,u,w⟩
        exact none ⟨_,(jumpEq j l u).mp w⟩
      rintro ⟨j,r,v,w⟩
      have p:=(s.bits j r).mp v
      exact none ⟨_,p,(sub p (s.take r v)).mpr w⟩
    rintro ⟨now,low,rest⟩
    refine ⟨fun e=>now (.inl e),?_⟩
    rintro ⟨x,p,w⟩
    rcases s.cases p with ⟨j,r,rfl⟩|⟨l,u⟩|⟨l,u⟩|⟨j,r,rfl⟩
    · have v:=(s.bits j r).mpr p
      exact rest ⟨j,r,v,(sub p (s.take r v)).mp w⟩
    · exact low ⟨x,l,u,(jumpEq x l u).mpr ⟨p,w⟩⟩
    · exact now (.inr (.inl ⟨x,l,u,p,w⟩))
    exact now (.inr (.inr ⟨j,r,p,w⟩))

theorem loss (lo:31≤a) (o:a%2=1) (hg:g=3 ∨ g=4) (front:Front a 8 allPts 0 P)
    (cap:∀ z,P z → z<a+6 ∨ 2*a-7≤z ∧ z<2*a) (r:i≤6) (no:¬P i)
    (after:∀ j,i<j→j≤6→P j) (v:View a P m) (w:n=Jet.digits P (2*a-7) 7) (nh:0<n) :
    Loss a 8 (Regular.mark a g) P ↔ accepted g i m n :=
  (make lo o front cap r no after v w nh).loss hg

#print axioms State.loss
#print axioms loss

end
end Interval.Eight.Rock
