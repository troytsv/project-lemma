import NearLineMiddleProtectedBase
namespace NearPass.Guarded
open Interval NearRim Band Hall
noncomputable section
variable {a c i j t b l m r x y z : Nat} {P Q : Board} {I : Mark}
set_option maxHeartbeats 1000000

theorem Core.bPrefix (s : Size a c) (u : Core a c r P) (l : i≤r) : U a P i=i := by
  unfold U; rw [popfull (by intro z j k; rw [←Nat.add_sub_of_le j]; exact u.below s (by omega))]
  omega

theorem Core.cPrefix (u : Core a c r P) (l : i≤r) : T a P i=i := by
  unfold T; rw [popfull (by intro z j k; rw [←Nat.add_sub_of_le j]; exact u.before _ (by omega))]
  omega

theorem Core.force (s : Size a c) (u : Core a c r P) (p : P (2*a+i)) (l : j≤i) : P (a+j) := by
  have := s.width; have := s.offset; have := u.bound _ p
  exact Hall.forced s u.toFrame p (by omega) (by omega) (by omega) (by unfold k; omega)

theorem adj (l : i<r) (h : i%2=r%2 ∨ 0<i) :
    ∃ y q, y<r ∧ y≠i ∧ q%2=r%2 ∧ q<r ∧
      ((q=i ∧ y=q+1) ∨ (q=y ∧ i=q+1)) := by
  by_cases e : i%2=r%2
  · exact ⟨i+1,i,by omega⟩
  exact ⟨i-1,i-1,by omega⟩

theorem Core.cPair (s : Size a c) (u : Core a c r P) (e : T a P a%2=r%2)
    (p : P (2*a+i)) (h : i%2=r%2 ∨ 0<i) :
    ∃ y q, P (2*a+y) ∧ y≠i ∧ q%2=r%2 ∧ q≤r ∧
      (q=i ∨ q=y ∨ q=r) ∧ (0<i → r%2=1 → 0<q) ∧
      (0<q → Core a c q (duo a c P (2*a+i) (2*a+y))) := by
  have := s.width; have := s.offset; have := u.le; have := u.bound _ p
  have h' : ∃ y q, P (2*a+y) ∧ y≠i ∧ q%2=r%2 ∧ q≤r ∧ q≤i ∧ q≤y ∧ (q=i ∨ q=y ∨ q=r) := by
    by_cases l : i<r
    · obtain ⟨y,q,t,n,g,j,k⟩ := adj l h
      exact ⟨y,q,u.before y t,n,by omega⟩
    have m : pop P (2*a+r) (2*a+a)%2=0 := by
      unfold T at e
      have f := firstFull u; unfold T at f
      rw [Gap.add _ (j:=2*a+r) (by omega) (by omega)] at e; omega
    obtain ⟨y,j,k,v,t⟩ := popOther (by omega) (by omega) p m
    obtain ⟨y,rfl⟩ := Nat.exists_eq_add_of_le (by omega : 2*a≤y)
    exact ⟨y,r,v,by omega⟩
  obtain ⟨y,q,v,t,g,j,k,l,b⟩ := h'
  refine ⟨y,q,v,t,g,j,b,by omega,?_⟩
  intro q'
  refine ⟨duoFrame u.toFrame (by omega) (by omega),fun z p => u.bound z p.1.1,q',by omega,?_,?_⟩
  · intro z i'
    exact (duoBefore (by omega) (by omega)).mpr ⟨u.before z (by omega),by omega⟩
  intro p
  have ne := (duoBefore (by omega) (by omega)).mp p
  exact u.absent (by rw [← (show q=r by omega)]; exact ne.1)

theorem pairFacts (s : Size a c) (u : Core a c r P) (p : P (2*a+i)) (q : P (2*a+j))
    (n : i≠j) :
    let Q := duo a c P (2*a+i) (2*a+j)
    above a Q=above a P ∧ U a Q (c-2)=U a P (c-2) ∧
    T a Q a+2=T a P a ∧ ∀ z, z<2*a → (Q z ↔ P z) := by
  have := s.width; have := u.bound _ p; have := u.bound _ q
  intro Q
  have eq : ∀ z, z<2*a → (Q z ↔ P z) := by
    intro z h; exact duoSame (by omega) (by omega) (by omega) (by omega)
  exact ⟨popEq (fun z _ j => eq _ j),popEq (fun z _ j => eq _ (by omega)),
    duoCount p q (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) c,eq⟩

#print axioms Core.cPair
end
end NearPass.Guarded
