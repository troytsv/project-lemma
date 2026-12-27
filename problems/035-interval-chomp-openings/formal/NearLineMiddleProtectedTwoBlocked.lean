import NearLineMiddleProtectedTwoSpare
namespace NearPass.Two
open Interval NearRim Hall
noncomputable section
variable {a c i j t b l m r x y z v w d h : Nat} {P Q : Board} {I : Mark}
set_option maxHeartbeats 1000000

theorem beforeLast (p : Left a c P b) (m : ∀ i, Left a c P i → i≤b) :
    L a c P=T a P b+1 := by
  have := p.1
  have e := tAll (t:=b+1) (P:=P) (a:=a) (c:=c) (by omega) (fun _ q=>by have := m _ q;omega)
  rw [←e];unfold T;rw [←Nat.add_assoc,pop,ite_eq_left (by omega),bit1 p.2]

theorem afterFirst (s : Size a c) (p : Right a c P b) (m : ∀ i, Right a c P i → b≤i) :
    F a c P=V a c P (b+1)+1 := by
  have := s.offset;have := s.width;have := p.1
  rw [←vAll s m];unfold V
  rw [Gap.add _ (j:=2*a+k a c+(b+1)) (by omega) (by unfold k;omega)]
  rw [popSingle (x:=2*a+k a c+b) (by omega) (by omega) p.2 (fun _ _ _ _=>by omega),Nat.add_comm]

theorem blocked (s : Size a c) (f : Rows a c P) (p : First a c P b)
    (e : above a P%2=b%2) (v : t≤k a c) (g : T a P t%2=1) (h : V a c P t%2=1)
    (d : ¬P (a+t)) : Reach a c P := by
  obtain ⟨u,w⟩ := missing s f d v
  rw [tAll v u] at g;rw [vAll s w] at h
  obtain ⟨j,q,m⟩ := leftMax (P:=P) (a:=a) (c:=c) (by omega)
  obtain ⟨i,r,n⟩ := rightMin s (P:=P) (by omega)
  have := p.mem.1;have := p.least j q;have := u j q;have := w i r;have := u b p.mem
  have := s.width;have := s.offset;have := r.1
  by_cases l : L a c P=1
  · by_cases k' : F a c P=1
    · exact singletons s f p r (by omega) e l k'
    have a' := afterFirst s r n
    obtain ⟨z,x,y,r',m'⟩ := popMin
      (show pop P (2*a+k a c+(i+1)) (3*a)≠0 by unfold V at a';omega)
    obtain ⟨d,rfl⟩:=Nat.exists_eq_add_of_le (by omega : 2*a+k a c≤z)
    have eq : V a c P (i+1)=1+V a c P (d+1) := by
      unfold V;rw [Gap.add _ (l:=2*a+k a c+(i+1)) (j:=2*a+k a c+(d+1)) (by omega) (by omega),
        popSingle (x:=2*a+k a c+d) (by omega) (by omega) r' (by
          intro t k b h; by_cases a : t=2*a+NearPass.k a c+d
          · exact a
          exact False.elim (m' t k (by omega) h))]
    have r2 : Right a c P d := ⟨by unfold k at *;omega,r'⟩
    have := r2.1
    refine splitShot s p e (t:=d+1) (by omega) (by unfold k;omega)
      (r2.force s f (by omega) (by unfold k;omega)) ?_ (by omega)
    rw [tAll (c:=c) (by unfold k;omega) (by intro y p;have := u y p;omega)];exact g
  have a' := beforeLast q m
  obtain ⟨z,x,y,r',m'⟩ := maxPoint (show pop P (2*a) (2*a+j)≠0 by unfold T at *;omega)
  obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le x
  have z0 : i≠0 := by intro eq;subst i;exact f.gap r'
  refine splitShot s p e (t:=i) (by omega) (by omega) (q.force s f (by omega)) ?_
    (by rw [vAll s (fun _ q => by have := w _ q;omega)];exact h)
  have eq : T a P j=T a P i+1 := by
    unfold T;rw [Gap.add _ (j:=2*a+i) (r:=2*a+j) (by omega) (by omega),
      popSingle (l:=2*a+i) (x:=2*a+i) (by omega) (by omega) r' (by
        intro t k b h; by_cases a : t=2*a+i;exact a;exact False.elim (m' t (by omega) b h))]
  omega

theorem restore (s : Size a c) (f : Rows a c P) (p : First a c P b)
    (e : above a P%2=b%2) (l : 0<t) (v : t≤k a c)
    (g : T a P t%2=1) (h : V a c P t%2=1) : Reach a c P := by
  by_cases d : P (a+t)
  · exact splitShot s p e l v d g h
  exact blocked s f p e v g h d

#print axioms restore
end
end NearPass.Two
