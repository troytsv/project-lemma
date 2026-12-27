import StrandHingeStep
import StrandShapeRight
import StrandShapeLeft
import StrandShapeEven
import StrandShapeTriad
import StrandFifteen
import Candidates

namespace Interval.Strand
noncomputable section
open Reply
variable {a c x y i : Nat}

theorem zero (s : Size a c) : counter a c 0 (a-1) := by
  have := s.line;have := s.bound;have := s.even
  refine answer s (by omega) (by omega) (by unfold D; omega) (by unfold D;omega) ?_
  let P := duo a c (field a c) 0 (a-1)
  have f : ∀ x, P x ↔ (1≤x ∧ x≤c) ∨ (2*a-c+1≤x ∧ x<2*a-1) := by
    intro x;unfold P duo cut field hole D;omega
  apply Plain.loss s
  change Plain a c P
  refine ⟨fun z t => by rw [f] at t;omega,by rw [f,f];omega,
        fun p => by rw [f] at p;omega,.inl (by rw [f];omega),?_,?_⟩
  · rw [popfull (by intro z u v;rw [f];omega)];omega
  rw [show pop P (2*a-c+1) (2*a)=pop P (2*a-c+1) (2*a-1) by
    rw [← Nat.sub_add_cancel (show 1≤2*a by omega),pop]
    rw [Nat.sub_add_cancel (show 1≤2*a by omega)]
    rw [bit0 (by rw [f];omega)]
    simp]
  rw [popfull (by intro z u v;rw [f];omega)];omega

theorem beyond (s : Size a c) (l : 2*a-c+3≤x) (r : x<2*a) :
    counter a c 1 x := by
  have := s.line;have := s.bound;have := s.even
  refine answer s (by omega) (by omega) (by unfold D; omega) (by unfold D;omega) ?_
  let P := duo a c (field a c) 1 x
  have f : ∀ z, P z ↔ z=0 ∨ (2≤z ∧ z≤c) ∨ z=a-1 ∨ z=a ∨
      (2*a-c+2≤z ∧ z≤2*a ∧ z≠x) := by
    intro z;unfold P duo cut field hole D;omega
  apply Hinged.loss (i:=2) s
  change Hinged a c 2 P
  refine ⟨by omega,fun _ => rfl,fun z t => by rw [f] at t;omega,?_,by rw [f,f];omega,.inl (by rw [f];omega),?_,?_⟩
  · exact ⟨(f _).mpr (.inl rfl),(f _).mpr (by omega),(f _).mpr (by omega),(f _).mpr (by omega)⟩
  · rw [popfull (by intro z u v;rw [f];omega)];omega
  have k := popDrop (P:=fun _ => True) (Q:=P) l r trivial (by intro z u v;rw [f,true_and];omega)
  rw [popfull (P:=fun _ => True) (by intros; trivial)] at k
  omega

theorem reject (h : counter a c x y) :
    ¬goodAt a c (mark a) (field a c) x ∧ ¬goodAt a c (mark a) (field a c) y :=
  ⟨fun g => (recursion.mp g.2).2 ⟨y,h.1⟩,fun g => (recursion.mp g.2).2 ⟨x,h.2⟩⟩

theorem narrow (s : Size a c) (h : goodAt a c (mark a) (field a c) x) :
    Entry a c x ∨ x=2*a := by
  have := s.line;have := s.bound;have := s.even
  have let3 : Entry a c 3 := ⟨s,by omega,by omega,by decide⟩
  have end3 : Entry a c (c-3) := ⟨s,by omega,by omega,by omega⟩
  have n : ¬ D a c 3 x ∨ x≤3 := by
    by_cases l : x≤3
    · exact .inr l
    exact .inl fun d => Rim.dominates (by omega) d (by omega) (Center.strategy let3) h
  have k : ¬ D a c (c-3) x ∨ x≤c-3 := by
    by_cases l : x≤c-3
    · exact .inr l
    exact .inl fun d => Rim.dominates (by omega) d (by omega) (Center.strategy end3) h
  have z := (reject (zero s)).1
  have e : x≠0 := by rintro rfl;exact z h
  have w : x≠a-1 := by rintro rfl;exact (reject (zero s)).2 h
  have i : x≠1 := by rintro rfl;exact (reject (Right.one s)).1 h
  have j : x≠2 := by rintro rfl;exact (reject (Right.two s)).1 h
  have l : x≠c-1 := by rintro rfl; exact (reject (Left.endA s)).1 h
  have r : x≠c := by rintro rfl;exact (reject (Triad.rightOne s)).1 h
  have b : x≠a := by rintro rfl;exact (reject (Even.mid (i:=4) s (by omega) (by omega) rfl)).2 h
  have d : x≠a+1 := by rintro rfl;exact (reject (Right.first s)).2 h
  have g : x≠a+2 := by rintro rfl;exact (reject (Left.second s)).2 h
  have u : x≠2*a+1 := by rintro rfl;exact (reject (Triad.rightOne s)).2 h
  have v : x≠2*a+2 := by rintro rfl;exact (reject (Triad.rightTwo s)).2 h
  by_cases top : 2*a-c+3≤x ∧ x<2*a
  · exact False.elim ((reject (beyond s top.1 top.2)).2 h)
  have f:=h.1
  unfold field hole at f
  unfold D at n k
  by_cases t : x=2*a
  · exact .inr t
  by_cases even : x%2=0
  · exact False.elim ((reject (Even.mid s (by omega) (by omega) even)).1 h)
  exact .inl ⟨s,by omega,by omega,by omega⟩

#print axioms zero
#print axioms beyond
#print axioms narrow
end
end Interval.Strand
