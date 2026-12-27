import NearLineMiddleAnchorPenTrailC
namespace NearPass.Anchor.Pen
open Interval NearRim Band Hall Two
noncomputable section
variable {a c x y i j l r z p h b t w u v m e : Nat} {P Q : Board}
set_option maxHeartbeats 1000000

theorem Alt.ends (s : Size a c) (f : Alt a c t P) :
    Regular a c 1 t (duo a c P (2*a+k a c+1) (2*a+k a c+t)) := by
  have := s.width; have := s.offset; have := s.even; have := s.odd; have ke : k a c = a+1-c := rfl
  have := f.low; have := f.high; have := f.odd; have := f.even; have := f.left; have := f.before
  let Q := duo a c P (2*a+k a c+1) (2*a+k a c+t)
  change Regular a c 1 t Q
  refine ⟨f.toTrail.pair s (by omega) (by omega) (by omega) (by omega) (.inr (.inr (by omega))),
    fun p => p.2 (.inl rfl),?_,fun p => False.elim (p.1.2 (.inl rfl)),fun _ p => p.1.2 (.inl rfl)⟩
  have n := f.tail;have j := f.upper.even (by omega)
  rw [Gap.add _ (j:=2*a+k a c+1) (by omega) (by omega),popEq (Q:=P) (r:=2*a+k a c+1)
    (fun z b u => duoSame (by omega) (by omega) (by omega) (by omega)),
    Gap.add _ (l:=2*a+k a c+1) (j:=2*a+k a c+2) (by omega) (by omega),
    pop0 (r:=2*a+k a c+2) (by intro z l u p;have := p.1.2;unfold D at this;omega),
    popEq (Q:=P) (l:=2*a+k a c+2) (fun z b u => duoSame (by omega) (by omega) (by omega) (by omega))]
  omega

theorem arrangeHead (p : P z) (b : l≤z) (v : z<r) (d : l+1<r)
    (g : P l ↔ P (l+1)) (n : pop P l r%2=0) :
    ∃ y, l≤y ∧ y<r ∧ P y ∧ y≠z ∧ (l≠z ∧ l≠y ↔ l+1≠z ∧ l+1≠y) := by
  by_cases h : z=l
  · subst z;exact ⟨_,by omega,d,g.mp p,by omega,by omega⟩
  by_cases j : z=l+1
  · subst z;exact ⟨_,by omega,by omega,g.mpr p,by omega,by omega⟩
  have e : bit P l=bit P (l+1) := by unfold bit;rw [propext g]
  rw [Gap.add _ (j:=l+1+1) (by omega) (by omega),pop,ite_eq_left (show l≤l+1 by omega),
    pop,ite_eq_left (Nat.le_refl _),pop0 (l:=l) (r:=l) (by intros;omega)] at n
  obtain ⟨y,u,w,t,r⟩ := popOther (by omega : l+1+1≤z) v p
    (show pop P (l+1+1) r%2=0 by omega)
  exact ⟨_,by omega,w,t,r,by omega⟩

theorem Alt.cMove (s : Size a c) (f : Alt a c t P)
    (p : P z) (d : 2*a<z) : Answer a c (UnitTrail a c) (cut a c P z) := by
  have := s.width; have := s.offset; have := s.even; have := s.odd; have ke : k a c = a+1-c := rfl
  have := f.low; have := f.high; have := f.odd; have := f.even; have := f.left; have := f.before
  have h := f.bound _ p
  by_cases e : z<2*a+k a c+1
  · obtain ⟨y,r,b,q,w,g,m,n⟩ : ∃ y, 2*a<y ∧ y<2*a+k a c+1 ∧ P y ∧ y≠z ∧
        Trail a c 1 t (duo a c P z y) ∧ pop (duo a c P z y) (2*a+t) (2*a+k a c+1)%2=0 ∧
        (2*a+t≠z ∧ 2*a+t≠y ↔ 2*a+t+1≠z ∧ 2*a+t+1≠y) := by
      by_cases b : z<2*a+t
      · obtain ⟨y,d,h,q,w,v⟩ := f.toTrail.lowC s p d b
        refine ⟨_,d,by omega,q,w,v,?_,by omega⟩
        rw [popEq (Q:=P) (fun z l r => duoSame (by omega) (by omega) (by omega) (by omega))]
        exact f.tail
      obtain ⟨y,l,r,q,n,a'⟩ := arrangeHead p (by omega) e (by omega) f.head f.tail
      refine ⟨y,by omega,r,q,n,f.toTrail.pair s d (by omega) (by omega) (by omega) 
        (.inr (.inr (by omega))),?_,a'⟩
      have := duoCount (a:=a) p q n.symm (by omega : 2*a+t≤z) e l r (by omega) c
      have := f.tail;omega
    refine .inr ⟨_,survives q w (by omega),.inr ⟨t,g,?_,m,
      (duoSame (by omega) (by omega) (by omega) (by omega)).mpr f.near,
      (duoSame (by omega) (by omega) (by omega) (by omega)).mpr f.tip,
      f.upper.byEq (by omega) (fun i d v => duoSame (by omega) (by omega) (by omega) (by omega))⟩⟩
    change duo a c P z y _ ↔ duo a c P z y _
    rw [duoBefore (by omega) (by omega),duoBefore (by omega) (by omega),f.head,n]
  by_cases x : z=2*a+k a c+1 ∨ z=2*a+k a c+t
  · exact again f.near f.tip (by omega) (by omega) (by omega) x (.inl ⟨1,t,f.ends s⟩)
  obtain ⟨i,b,u,g,q,w,l⟩ := f.upper.mate p (by omega) (by omega) (by omega)
  apply again q w (by omega) (by omega) (by omega) l
  refine .inr ⟨t,f.toTrail.pair s (by omega) (by omega) (by omega) (by omega)
    (.inr (.inr (by omega))),?_,?_,(duoSame (by omega) (by omega) (by omega) (by omega)).mpr f.near,
    (duoSame (by omega) (by omega) (by omega) (by omega)).mpr f.tip,
    f.upper.drop (i:=i) (by omega) (fun j d v => duoBefore (by omega) (by omega)) g⟩
  · rw [duoSame (by omega) (by omega) (by omega) (by omega),
      duoSame (by omega) (by omega) (by omega) (by omega)];exact f.head
  rw [popEq (Q:=P) (fun z l r => duoSame (by omega) (by omega) (by omega) (by omega))]
  exact f.tail


end
end NearPass.Anchor.Pen
