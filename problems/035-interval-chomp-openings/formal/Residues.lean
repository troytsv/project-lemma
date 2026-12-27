import Slopes
namespace Twins
open JournalSix Fixed Interval
noncomputable section
variable {a c i k h q d n u t j v w : Nat} {P : Board}

variable {x y : Node}
variable (s : Shape a c i k h q d)
include s

theorem Shape.atCell (z : u<a) :
    Fixed.left a c (a+i) ((1+t)*a+u) ↔ openCell a k i (t*k) u := by
  rw [cell s.lt s.small.2.2 z,show a-c=k from by have := s.width; omega]

theorem Shape.legal (e : Inside i h q d x) : Fixed.left a c (a+i) (num a k i x) := by
  have sm := s.small; have div := s.div; have rm := s.rem
  have bd := s.bounds e
  have l := Nat.mul_le_mul_right k e.1
  unfold num
  by_cases p : offset k i x<a
  · rw [s.atCell p]
    unfold openCell
    by_cases g : x.t<q
    · have v := bd.2.1 g
      cases w : x.up
      · have := bd.2.2.1 w;omega
      have := bd.2.2.2.1 w;omega
    have u : x.t=q := by have := e.1;omega
    rw [u]
    cases w : x.up
    · have := bd.2.2.1 w;omega
    have := bd.2.2.2.1 w
    rw [u] at this; omega
  have tq : x.t=q := by have := e.1; have := bd.2.2.2.2; omega
  have fx : x.up=true := by
    cases f : x.up
    · have := bd.2.2.1 f; omega
    rfl
  have id : offset k i x=q*k+i+x.j := by simp [offset,fx,tq]
  rw [tq,show (1+q)*a+offset k i x=(1+(q+1))*a+(offset k i x-a) by
     rw [← Nat.add_assoc,Nat.succ_mul]; omega]
  rw [s.atCell (by omega),Nat.succ_mul]
  unfold Inside at e
  have := e.2.2.resolve_left (by simp [fx])
  have := this.2.2 tq; have := e.2.1
  unfold openCell; omega

theorem Shape.find (e : Fixed.left a c (a+i) n) :
    ∃ x, Inside i h q d x ∧ num a k i x=n := by
  have sm := s.small; have div := s.div; have rm := s.rem; have side := s.sides
  obtain ⟨t,u,rfl,v⟩ := express s.lt sm.2.2 e
  rw [show a-c=k by have := s.width; omega] at v
  unfold openCell at v
  by_cases r : t≤q
  · by_cases j : u<i
    · refine ⟨⟨false,t,i-u⟩,?_,?_⟩
      · simp [Inside]; omega
      simp [num,offset]; omega
    refine ⟨⟨true,t,u-(t*k+i)⟩,?_,?_⟩
    · have eq : t=q → t*k=q*k := fun f => congrArg (·*k) f
      simp only [Inside]
      refine ⟨r,by omega,.inr ⟨trivial,by omega,fun g => ?_⟩⟩
      have := eq g;omega
    simp [num,offset]; omega
  have ge := Nat.mul_le_mul_right k (show q+1≤t by omega)
  rw [Nat.succ_mul] at ge
  have ub : t≤q+1 := by
    apply Nat.le_of_not_gt;intro g
    have := Nat.mul_le_mul_right k (show q+1+1≤t by omega)
    rw [Nat.succ_mul,Nat.succ_mul] at this
    omega
  obtain rfl : t=q+1 := by omega
  rw [Nat.succ_mul] at v
  refine ⟨⟨true,q,d+u-i⟩,?_,?_⟩
  · simp [Inside]; omega
  simp only [num,offset,↓reduceIte]
  rw [← Nat.add_assoc 1 q 1,Nat.succ_mul]
  omega

#print axioms Shape.find
#print axioms Shape.hits

end
end Twins
