import FanPassZero
namespace Rim.Fans
open Interval
noncomputable section
variable {a c i x y z u v : Nat} {P Q : Board}
theorem oneGround (s : Size a c) (g : Legal a c P) (t : P (a-1))
    (k : i<a-c) (r : small a i P) (p : P a) (j : ¬P (2*a))
    (n : ground a c P%2=1) : Win a c P := by
  have := s.offset;have := s.width
  have below (z) (q : P z) (b : a<z) : D a c 1 z := by
    have := r _ q
    have ne : z≠2*a := fun e => j (e ▸ q)
    unfold D; omega
  by_cases w : ∃ y, 0<y ∧ y<a-c ∧ P y
  · have v : ∃ y, 0<y ∧ y<a-c ∧ P y ∧ ∀ z, cut a c P y z → z≤a := by
      by_cases e : P 1
      · exact ⟨1,by omega,by omega,e,fun z h => Nat.le_of_not_lt (fun u => h.2 (below z h.1 u))⟩
      obtain ⟨y,l,b,h⟩ := w
      exact ⟨y,l,b,h,fun z f => Nat.le_of_not_lt (fun u =>
        e (forceA s g f.1 (by omega) (below z f.1 u)))⟩
    obtain ⟨y,l,b,h,d⟩ := v
    exact Play.pick h (singleton s (step g _) (survives t (by omega) (by omega))
      (survives p (by omega) (by omega)) d (by have := grDrop h b;omega))
  have z := forceA s g p (x:=0) (by omega) (by unfold D;omega)
  apply Play.pick p
  have zero (z) (q : cut a c P a z) : z=0 ∨ z=a-1 := by
    have l := g.1 _ q.1;unfold second hole at l
    have ne : z≠a := fun d => q.2 (.inl d.symm)
    have u : z≤a := Nat.le_of_not_lt fun d =>
      w ⟨1,by omega,by omega,forceA s g q.1 (by omega) (below z q.1 d)⟩
    exact Classical.byContradiction (fun f => w ⟨z,by omega,by omega,q.1⟩)
  exact emptyOdd s (step g _) (survives t (by omega) (by omega))
    (by intro x q;have := zero _ q;omega) (survives z (by omega) (by omega))
    (iff_of_false (by intro h;have := zero _ h;omega) (by intro h;have := zero _ h;omega))
    (by rwa [grSame (by omega)])

theorem one (s : Size a c) (g : Legal a c P) (t : P (a-1))
    (k : i<a-c) (r : small a i P) (p : P a) (j : ¬P (2*a))
    (n : ground a c P%2=0) (l : low a i P%2=1) (e : top a i P%2=0) : Lose a c P := by
  have := s.offset;have := s.width
  apply rule (I:=fun Q => Q (a-1) ∧ small a i Q ∧ Q a ∧ ¬Q (2*a) ∧
    ground a c Q%2=0 ∧ low a i Q%2=1 ∧ top a i Q%2=0)
    g (by intro z q;have := r _ q;omega) ⟨t,r,p,j,n,l,e⟩
  rintro Q u ⟨t,r,p,j,n,l,e⟩ ih
  refine ⟨safeB s u p,?_⟩
  intro x q
  have d := u.1 _ q;unfold second hole at d
  have w := r _ q
  by_cases et : x=a-1
  · subst x; exact noT s u k (fun _ h => (r _ h).imp_right Or.inr)
      (by omega) (by rw [vanish s r];simp)
  have tt := survives (a:=a) (c:=c) (x:=x) t (by omega) (by omega)
  by_cases ex : x=0
  · subst x;exact Play.exit ⟨tt,.inl (gone _ _ _ _)⟩
  by_cases ea : x<a
  · exact oneGround s (step u _) tt k (fun _ h => r _ h.1)
      (survives p (by omega) (by omega)) (fun h => j h.1)
      (by have := grDrop (a:=a) (c:=c) q (by omega);omega)
  by_cases eb : x<2*a
  · exact byT s (step u _) tt k (fun _ h => r _ h.1)
      (by rwa [grSame (by omega)])
      (by unfold low at *;have := dPop (a:=a) (c:=c) (l:=a) (r:=a+i)
            (by omega) (by omega) (by omega) q;omega)
  obtain ⟨y,b,h,v,ne⟩ := popOther (l:=2*a) (r:=2*a+i) (by omega) (by omega) q e
  have py := survives (a:=a) (c:=c) (x:=x) v ne (by omega)
  refine Play.pick py (ih x q y py ⟨survives tt (by omega) (by omega),
    fun _ f => r _ f.1.1,survives (survives p (by omega) (by omega)) (by omega) (by omega),
    fun f => j f.1.1,?_,?_,?_⟩)
  · unfold duo; rwa [grSame (by omega),grSame (by omega)]
  · unfold duo low; rw [cPop (by omega) (by omega),cPop (by omega) (by omega)];exact l
  unfold duo top
  have := dPop (a:=a) (c:=c) (l:=2*a) (r:=2*a+i) (by omega) (by omega) (by omega) q
  have := dPop (a:=a) (c:=c) (l:=2*a) (r:=2*a+i) (by omega) b h py
  unfold top at e;omega

#print axioms one
end
end Rim.Fans
