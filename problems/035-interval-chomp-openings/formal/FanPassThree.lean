import FanPassExtend
namespace Rim.Fans
open Interval
noncomputable section
variable {a c i x y z u v : Nat} {P Q : Board}
theorem three (s : Size a c) (g : Legal a c P) (t : P (a-1)) (k : i<a-c)
    (b : ∀ v, P v → v<a+i) (z : P 0) (o : P 1) (d : P 2)
    (na : ¬P a) (n : ground a c P%2=1) (l : low a i P%2=0)
    (no : ¬least a i P 2) : Lose a c P := by
  have := s.width;have := s.offset
  apply rule (I:=fun Q => Q (a-1) ∧ (∀ v, Q v → v<a+i) ∧ Q 0 ∧ Q 1 ∧ Q 2 ∧ ¬Q a ∧
    ground a c Q%2=1 ∧ low a i Q%2=0 ∧ ¬least a i Q 2)
    g (by intro z q;have := b _ q;omega) ⟨t,b,z,o,d,na,n,l,no⟩
  rintro Q u ⟨t,b,z,o,d,na,n,l,no⟩ ih
  refine ⟨fun h => h.2.elim (fun v => v z) (fun v => v.1.mp o d),?_⟩
  intro x q
  have h := u.1 _ q;unfold second hole at h
  have bx := b _ q
  by_cases et : x=a-1
  · subst x; exact noT s u k (fun _ p => .inl (b _ p)) (by omega) (by omega)
  have tt := survives (a:=a) (c:=c) (x:=x) t (by omega) (by omega)
  by_cases ex : x=0
  · subst x; exact Play.exit ⟨tt,.inl (gone _ _ _ _)⟩
  by_cases eb : a≤x
  · have hit : ∃ y, a≤y ∧ y<a+i ∧ cut a c Q x y ∧ ¬duo a c Q x y (a+2) := by
      by_cases v : cut a c Q x (a+2)
      · exact ⟨_,by omega,b _ v.1,v,gone _ _ _ _⟩
      obtain ⟨y,l,r,p,e⟩ := popOther eb bx q l
      exact ⟨_,l,r,survives p e (by omega),fun f => v f.1⟩
    obtain ⟨y,lo,hi,py,ty⟩ := hit
    have keep {v} (p : Q v) (r : v<a) : duo a c Q x y v :=
      survives (survives p (by omega) (by omega)) (by omega) (by omega)
    refine Play.pick py (ih x q y py ⟨keep t (by omega),fun _ p => b _ p.1.1,
      keep z (by omega),keep o (by omega),keep d (by omega),fun p => na p.1.1,
      ?_,?_,fun e => ty e.2.1⟩)
    · unfold duo; rwa [grSame (by omega),grSame (by omega)]
    have := popPair q py eb bx lo hi (by omega) (by omega)
    unfold low at *;omega
  have xh : x<a-c := by omega
  have zz := survives (a:=a) (c:=c) (x:=x) z (by omega) (by omega)
  have bd (y) (p : cut a c Q x y) : y<a+x := by
    have := b _ p.1;have := p.2;unfold D at this;omega
  by_cases e1 : x=1
  · subst x
    exact Play.exit ⟨tt,.inr ⟨iff_of_false (gone _ _ _ _) (fun v =>
      v (survives d (by omega) (by omega))),fun v => na v.1,
      fun v => by have := bd _ v;omega⟩⟩
  have oo := survives (a:=a) (c:=c) (x:=x) o (by omega) (by omega)
  have nn := grDrop q xh
  by_cases e2 : x=2
  · subst x
    refine Play.pick oo (emptyOdd s (pair u _ _) (survives tt (by omega) (by omega))
      ?_ (survives zz (by omega) (by omega))
      (iff_of_false (gone _ _ _ _) (fun f => gone _ _ _ _ f.1)) ?_)
    · intro v p
      have ne : v≠a := fun e => na (e ▸ p.1.1)
      have := bd _ p.1;have := p.2;unfold D at this;omega
    have := grDrop (a:=a) (c:=c) oo (by omega);omega
  by_cases ev : low a i (cut a c Q x)%2=0
  · exact byT s (step u _) tt k (fun _ f => .inl (b _ f.1)) (by omega) ev
  have dd := survives (a:=a) (c:=c) (x:=x) d (by omega) (by omega)
  by_cases w : cut a c Q x (a+1)
  · refine Play.pick dd (single s (pair u _ _) (survives tt (by omega) (by omega))
      ?_ (survives zz (by omega) (by omega)) (survives oo (by omega) (by omega))
      (gone _ _ _ _) (survives w (by omega) (by omega))
      (by have := grDrop (a:=a) (c:=c) dd (by omega);omega))
    intro v p
    have ne : v≠a := fun e => na (e ▸ p.1.1)
    have := b _ p.1.1;have := p.2;unfold D at this;omega
  obtain ⟨y,r,e,p,m⟩ := popMin (P:=cut a c Q x) (l:=a) (r:=a+i)
    (by unfold low at ev; omega)
  have ly : a+2<y := by
    have ne : y≠a := fun e => na (e ▸ p.1)
    have ne1 : y≠a+1 := fun e => w (e ▸ p)
    by_cases e2 : y=a+2
    · subst y
      apply False.elim
      refine no ⟨by omega,p.1,?_⟩
      intro j l h
      have := m (a+j) (by omega) (by omega) (survives h (by omega) (by omega))
      contradiction
    omega
  have qa := forceA s (step u _) p (x:=y-a) (by omega) (by unfold D;omega)
  refine Play.pick qa (emptyOdd s (pair u _ _) (survives tt (by omega) (by omega))
    ?_ (survives zz (by omega) (by omega))
    (iff_of_true (survives oo (by omega) (by omega)) (survives dd (by omega) (by omega)))
    (by have := grDrop (a:=a) (c:=c) qa (by omega);omega))
  intro v p0
  have := b _ p0.1.1; have := p0.2;unfold D at this
  exact Nat.lt_of_not_ge fun l => m v l (by omega) p0.1
#print axioms three
end
end Rim.Fans
