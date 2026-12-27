import NearLineMiddleProtectedTwoSplit
namespace NearPass.Two
open Interval NearRim Hall
noncomputable section
variable {a c i j t b l m r x y z v w d h : Nat} {P Q : Board} {I : Mark}
set_option maxHeartbeats 1000000

theorem Left.force (s : Size a c) (f : Rows a c P) (p : Left a c P b) (l : t≤b) : P (a+t) := by
  have := p.1
  exact forced s f.toFrame p.2 (by omega) (f.bound _ p.2) (by omega) (by omega)

theorem Right.force (s : Size a c) (f : Rows a c P) (p : Right a c P b)
    (l : b<t) (v : t≤k a c+b) : P (a+t) :=
  forced s f.toFrame p.2 (by omega) (f.bound _ p.2) (by omega) (by omega)

theorem spare (s : Size a c) (f : Rows a c P) (p : Left a c P b) (q : Right a c P i)
    (h : b≤i) (e : above a P%2=b%2) :
    ∃ x, a<x ∧ x<2*a ∧ P x ∧ b+a<x ∧ (x≤a+i ∨ a+k a c+i<x) := by
  have := s.width;have := s.offset;have := s.even;have := s.odd;have := q.1
  have top : a+k a c+i<2*a := by unfold k;omega
  have j : a+i≤a+k a c+i := by omega
  have v : k a c%2=0 := by unfold k;omega
  have n : pop P a (a+b+1)=b+1 := by
    rw [popfull (by intro z l r;obtain ⟨t,rfl⟩:=Nat.exists_eq_add_of_le l;exact p.force s f (by omega))]
    omega
  have m : pop P (a+i+1) (a+k a c+i+1)=k a c := by
    rw [popfull (by intro z l r;obtain ⟨t,rfl⟩:=Nat.exists_eq_add_of_le (by omega : a≤z)
                    exact q.force s f (by omega) (by omega))]
    omega
  unfold above at e
  rw [Gap.add _ (j:=a+b+1) (by omega) (by omega),n,Gap.add _ (l:=a+b+1)
    (j:=a+i+1) (by omega) (by omega),Gap.add _ (l:=a+i+1) (j:=a+k a c+i+1)
    (by omega) (by omega),m] at e
  by_cases d : pop P (a+b+1) (a+i+1)=0
  · obtain ⟨x,l,r,w⟩ := popPoint (show pop P (a+k a c+i+1) (2*a)≠0 by omega)
    exact ⟨x,by omega,r,w,by omega,by omega⟩
  obtain ⟨x,l,r,w⟩ := popPoint d
  exact ⟨x,by omega,by omega,w,by omega,by omega⟩

theorem singletons (s : Size a c) (f : Rows a c P) (p : First a c P b) (q : Right a c P i)
    (h : b≤i) (e : above a P%2=b%2) (l : L a c P=1) (r : F a c P=1) : Reach a c P := by
  obtain ⟨x,m,n,w,g,d⟩ := spare s f p.mem q h e
  have := s.width;have := s.offset
  have z : above a (cut a c P x)+1=above a P := dPop (by omega) (by omega) n w
  have lp : Left a c (cut a c P x) b := ⟨p.mem.1,
    (bMove s (by omega) n (by omega) (f.bound _ p.mem.2)).mpr ⟨p.mem.2,by omega⟩⟩
  have rp : Right a c (cut a c P x) i := ⟨q.1,
    (bMove s (by omega) n (by omega) (f.bound _ q.2)).mpr ⟨q.2,by omega⟩⟩
  have ls : ∀ y, Left a c (cut a c P x) y → y=b := fun _ j=>p.mem.uniq s l ⟨j.1,j.2.1⟩
  have rs : ∀ y, Right a c (cut a c P x) y → y=i := fun _ j=>q.uniq s r ⟨j.1,j.2.1⟩
  have u := lp.only ls;have v := rp.only s rs
  refine ⟨x,m,w,splitValid s ⟨lp,fun _ j=>by have := ls _ j;omega⟩ (by omega) (by omega) (by omega) ?_⟩
  by_cases e : b=i
  · subst i;exact .inr ⟨u,v,rp⟩
  exact .inl ⟨i,fun _ j=>by have := ls _ j;omega,fun _ j=>by have := rs _ j;omega⟩

#print axioms singletons
end
end NearPass.Two
