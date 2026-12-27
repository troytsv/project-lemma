import NearLineMiddleProtectedTwoEven
namespace NearPass.Two
open Interval NearRim Hall
noncomputable section
variable {a c i j t b l m r x y z v w d h : Nat} {P Q : Board} {I : Mark}
set_option maxHeartbeats 1000000

theorem second (s : Size a c) (q : Right a c P i) (g : ∀ z, Right a c P z → i≤z)
    (d : F a c P≠1) : ∃ j, Right a c P j ∧ i<j ∧ ∀ z, Right a c P z → z<j → z=i := by
  have := s.width;have := s.offset
  have e := afterFirst s q g
  obtain ⟨z,l,r,w,m⟩ := popMin (show pop P (2*a+k a c+(i+1)) (3*a)≠0 by unfold V at e;omega)
  obtain ⟨j,rfl⟩:=Nat.exists_eq_add_of_le (by omega : 2*a+k a c≤z)
  refine ⟨j,⟨by unfold k at *;omega,w⟩,by omega,?_⟩
  intro t p h;have := g t p
  exact Classical.byContradiction fun y=>m _ (by omega) (by omega) p.2

theorem shrink (s : Size a c) (f : Rows a c P) (o : above a P%2=1)
    (p : First a c P b) (g : L a c P%2=1) (q : Right a c P i)
    (h : ∀ z, Right a c P z → i≤z) (d : F a c P≠1)
    (alt : (i≤b ∧ (i=b → L a c P≠1)) ∨ b%2=1) : Reach a c P := by
  have := s.width;have := s.offset
  obtain ⟨j,r,w,m⟩ := second s q h d
  have b' := r.force s f (t:=k a c+j) (by unfold k;omega) (by omega)
  have u := trim s r.1 b'
  let Q := cut a c P (a+(k a c+j))
  have v : Right a c Q i := (u.right _).mpr ⟨q,w⟩
  have uniq : ∀ z, Right a c Q z → z=i := fun _ p=>m _ ((u.right _).mp p).1 ((u.right _).mp p).2
  have ec : T a Q a%2=0 := by rw [counts s,lEq u.left,v.only s uniq];omega
  have := u.b
  refine ⟨a+(k a c+j),by unfold k;omega,b',.inl ⟨by omega,ec,?_⟩⟩
  intro x y e
  have := (u.first y).unique p
  have g1 : i≤x := by omega
  refine ⟨?_,fun t=>by have := uniq _ t.2.2;have := t.1;rw [lEq u.left] at this;omega⟩
  intro t l v w r
  obtain ⟨z,h,d⟩:=tPoint v (show T a (cut a c P (a+(k a c+j))) t≠0 by omega)
  obtain ⟨y',n,m'⟩:=vPoint s (show V a c (cut a c P (a+(k a c+j))) t≠0 by omega)
  have := y.least z h;have := uniq _ n;omega

theorem align (s : Size a c) (f : Rows a c P) (o : above a P%2=1) (p : First a c P b)
    (g : L a c P%2=1) (q : Right a c P i) (h : ∀ z, Right a c P z → i≤z)
    (m : ¬Reach a c P) : b≤i ∧ F a c P%2=1 := by
  have := p.mem.1
  have pos : 0<b := Nat.pos_of_ne_zero (fun e=>by subst b;exact f.gap p.mem.2)
  have l : T a P b=0 := by
    apply Classical.byContradiction;intro d;obtain ⟨z,w,j⟩:=tPoint (Nat.le_of_lt p.mem.1) d
    have := p.least z w;omega
  have v : V a c P b%2=1 := by
    by_cases d : V a c P b%2=1
    · exact d
    exact False.elim (m (clearShot s o pos (Nat.le_of_lt p.mem.1) (p.mem.force s f (by omega)) (by omega) (by omega)))
  by_cases j : i<b
  · by_cases d : F a c P=1
    · obtain ⟨x,r,w⟩:=vPoint s (show V a c P b≠0 by omega)
      have := q.uniq s d r;omega
    exact False.elim (m (shrink s f o p g q h d (.inl ⟨by omega,by omega⟩)))
  rw [vAll s (by intro x r;have := h x r;omega)] at v
  exact ⟨by omega,v⟩

#print axioms align
end
end NearPass.Two
