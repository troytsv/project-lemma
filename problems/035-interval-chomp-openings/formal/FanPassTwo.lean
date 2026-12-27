import FanPassThree
namespace Rim.Fans
open Interval
noncomputable section
variable {a c i x y z u v : Nat} {P Q : Board}
structure Crest (a c i : Nat) (P : Board) : Prop where
  t : P (a-1)
  size : i=3 ∨ i=c-1
  n : ground a c P%2=0
  a1 : P 1
  a2 : P 2
  endPt : P (a-c-1)
  a3 : i>3 → P 3
  bound : small a i P
  b : ∀ j, j<i → P (a+j)
  j : ∀ j, j<i → (P (2*a+j) ↔ j≠1)

theorem crestLoss (s : Size a c) (g : Legal a c P) (h : Crest a c i P) :
    Lose a c P := by
  have := s.width;have := s.offset;have := s.even
  apply rule (I:=fun Q => ∃ i, Crest a c i Q) g (by
    intro z p;have := h.size;have := h.bound _ p;omega) ⟨_,h⟩
  rintro Q u ⟨i,h⟩ ih
  have b := h.size;have n := h.n
  have p : Q a := h.b 0 (by omega)
  have z := forceA s u p (x:=0) (by omega) (by unfold D;omega)
  have m : low a i Q=i := by
    unfold low;rw [popfull (by intro j _ _;rw [show j=a+(j-a) by omega];apply h.b;omega)];omega
  have d : top a i Q+1=i := by
    have f := popDrop (P:=allPts) (Q:=Q) (l:=2*a) (r:=2*a+i) (x:=2*a+1)
      (by omega) (by omega) True.intro (by
        intro v _ _;rw [show v=2*a+(v-2*a) by omega,h.j _ (by omega)]
        simp only [allPts,true_and];omega)
    rw [popfull (P:=allPts) (fun _ _ _ => True.intro)] at f;unfold top;omega
  refine ⟨safeB s u p,?_⟩
  intro x q
  have bx := h.bound _ q
  have l := u.1 _ q;unfold second hole at l
  by_cases et : x=a-1
  · subst x; exact noT s u (by omega) (fun _ p => (h.bound _ p).imp_right Or.inr)
      (by omega) (by rw [vanish s h.bound];simp)
  have t := survives (a:=a) (c:=c) (x:=x) h.t (by omega) (by omega)
  by_cases ex : x=0
  · subst x;exact Play.exit ⟨t,.inl (gone _ _ _ _)⟩
  by_cases hi : 2*a≤x
  · have pairC : ∃ y, 2*a≤y ∧ y<2*a+i ∧ cut a c Q x y ∧ (x=2*a ∨ y=2*a) := by
      by_cases e : x=2*a
      · exact ⟨2*a+2,by omega,by omega,survives ((h.j 2 (by omega)).mpr (by omega))
          (by omega) (by omega),.inl e⟩
      exact ⟨2*a,by omega,by omega,survives ((h.j 0 (by omega)).mpr (by omega))
          (by omega) (by omega),.inr rfl⟩
    obtain ⟨y,lo,up,v,e⟩ := pairC
    refine Play.pick v (one s (pair u _ _) (survives t (by omega) (by omega))
      (i:=i) (by omega) (fun _ f => h.bound _ f.1.1)
      (survives (survives p (by omega) (by omega)) (by omega) (by omega))
      (by intro f;have := f.2;have w := f.1.2;unfold D at this w;omega)
      (by rwa [grSame (by omega),grSame (by omega)]) ?_ ?_)
    · unfold low;rw [cPop (by omega) (by omega),cPop (by omega) (by omega)]
      unfold low at m;omega
    have := popPair q v hi (by omega) lo up (by omega) (by omega)
    unfold duo at this;unfold top at *;omega
  by_cases eb : a≤x
  · exact byT s (step u _) t (by omega) (fun _ f => h.bound _ f.1)
      (by rwa [grSame (by omega)])
      (by unfold low at *;have := dPop (a:=a) (c:=c) (r:=a+i) (by omega) eb (by omega) q;omega)
  have k : x<a-c := by omega
  have pp := survives (a:=a) (c:=c) (x:=x) p (by omega) (by omega)
  have nx := grDrop q k
  by_cases e2 : x=2
  · subst x
    refine Play.pick pp (single s (pair u _ _) (survives t (by omega) (by omega))
      ?_ (survives (survives z (by omega) (by omega)) (by omega) (by omega))
      (survives (survives h.a1 (by omega) (by omega)) (by omega) (by omega))
      (fun f => gone _ _ _ _ f.1)
      (survives (survives (h.b 1 (by omega)) (by omega) (by omega)) (by omega) (by omega))
      (by rw [grSame (by omega)];omega))
    rintro y ⟨⟨p,w⟩,v⟩
    have := h.bound _ p;unfold D at w v;omega
  by_cases big : c-1<x
  · have v := survives (a:=a) (c:=c) (x:=x) h.a1 (by omega) (by omega)
    refine Play.pick v (singleton s (pair u _ _) (survives t (by omega) (by omega))
      (survives pp (by omega) (by omega)) ?_
      (by have := grDrop (a:=a) (c:=c) v (by omega);omega))
    rintro y ⟨⟨p,w⟩,v⟩
    have := h.bound _ p;unfold D at w v;omega
  by_cases even : x<i ∧ x%2=0
  · have v := survives (a:=a) (c:=c) (x:=x) (h.a3 (by omega)) (by omega) (by omega)
    have keep {y} (p : Q y) (k : y<a+3) (e : y≠x) (e' : y≠3) : duo a c Q x 3 y :=
      survives (survives p e (by omega)) e' (by omega)
    refine Play.pick v (ih x q 3 v ⟨3,keep h.t (by omega) (by omega) (by omega),.inl rfl,
      (by have := grTwo q k v (by omega);omega),
      keep h.a1 (by omega) (by omega) (by omega),keep h.a2 (by omega) (by omega) (by omega),
      keep h.endPt (by omega) (by omega) (by omega),by omega,?_,?_,?_⟩)
    · rintro y ⟨⟨p,_⟩,d⟩;have := h.bound _ p;unfold D at d;omega
    · exact fun j l => keep (h.b _ (by omega)) (by omega) (by omega) (by omega)
    intro j l
    exact ⟨fun f => (h.j j (by omega)).mp f.1.1,fun e =>
      ⟨⟨(h.j j (by omega)).mpr e,by unfold D;omega⟩,by unfold D;omega⟩⟩
  have v := survives (a:=a) (c:=c) (x:=x) h.endPt (by omega) (by omega)
  have r (y) (p : duo a c Q x (a-c-1) y) : y<a+min i x := by
    have := h.bound _ p.1.1;have u := p.1.2; have v := p.2;unfold D at u v;omega
  refine Play.pick v (one s (pair u _ _) (survives t (by omega) (by omega))
    (i:=min i x) (by omega) (fun _ h => .inl (r _ h)) (survives pp (by omega) (by omega))
    (by intro h;have := r _ h;omega)
    (by have := grDrop (a:=a) (c:=c) v (by omega);omega) ?_ ?_)
  · unfold low;rw [popfull (by
      intro y l m;rw [show y=a+(y-a) by omega]
      exact survives (survives (h.b _ (by omega)) (by omega) (by omega)) (by omega) (by omega))]
    omega
  unfold top;rw [pop0 (by intro z _ _ p;have := r _ p;omega)]

theorem two (s : Size a c) (g : Legal a c P) (t : P (a-1)) (m : miss a c (c-1) P)
    (b : small a (c-1) P) (l : ∀ j, j<c-1 → P (a+j))
    (j : ∀ j, j<c-1 → (P (2*a+j) ↔ j≠1)) : Lose a c P := by
  have := s.width;have := s.offset
  exact crestLoss s g (i:=c-1) ⟨t,.inr rfl,grMiss s (by omega) m,
    (m _ (by omega)).mpr (by omega),(m _ (by omega)).mpr (by omega),
    (m _ (by omega)).mpr (by omega),fun _ => (m _ (by omega)).mpr (by omega),b,l,j⟩
#print axioms two
end
end Rim.Fans
