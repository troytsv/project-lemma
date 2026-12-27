import NearLineMiddleSwitchRailCount
namespace NearPass.Switch.Rails
open Interval NearRim Hall Band
noncomputable section
variable {a c i j t b l m r x y z d w v h q u b1 h1 : Nat} {P Q : Board} {I : Mark}
set_option maxHeartbeats 1000000

open Anchor hiding Packet Wing
theorem Rise.zeroAfter (s : Size a c) (tl : TwoRowsLaw a c) {h1 : Nat} (h : Rise a c h1 y r P)
    (p : P (a+i)) (l : c-2≤i) (d : i<a) (e : T a (cut a c P (a+i)) a%2=1) :
    goodAt a c off (cut a c P (a+i)) (2*a) := by
  have :=s.width;have :=s.offset;have :=s.even;have :=s.odd;have ke : k a c=a+1-c := rfl
  have :=h.odd;have :=h.top;have :=h.before;have :=h.pos;have :=h.span
  let Q:=duo a c P (a+i) (2*a)
  let R:=cut a c P (a+i)
  have v : R (2*a) := survives ((h.lowC 0 (by omega)).mpr (by omega)) (by omega) (by omega)
  have b : Rows a c Q := by
    refine ⟨duoFrame h.toFrame (by omega) (by omega),?_,
      (duoSame (by omega) (by omega) (by omega) (by omega)).mpr (h.prefixB 0 (by omega)),
      fun p =>p.2 (.inl rfl)⟩
    intro z p;have :=h.roof _ p.1.1;have :=p.2;unfold D at this;omega
  have eb : above a Q%2=0 := by
    have v : above a R+1=above a P :=dPop (by omega) (by omega) (by omega) p
    have g : above a Q=above a R := cPop (by omega) (by omega)
    have :=(h.counts s).2.1;omega
  have ec : T a Q a%2=0 := by
    have y : T a Q a+1=T a R a := dPop (by omega) (by omega) (by omega) v
    change T a R a%2=1 at e;omega
  
  refine ⟨v,show Loss a c off Q from ?_⟩

  apply (tl b).mpr
  refine .inl ⟨eb,ec,?_⟩
  intro t u o
  have z := (h.lowC _ u.mem.1).mp u.mem.2.1.1
  by_cases j : 1<r
  · have lt := u.least 1 ⟨by omega,(duoSame (by omega) (by omega) (by omega) (by omega)).mpr ((h.lowC _ (by omega)).mpr j)⟩
    have := u.mem.2.2
    unfold D at this;omega
  have := u.mem.2.2;unfold D at this;omega

theorem Rise.rem (s : Size a c) (f : Rise a c h y r P)
    (l : c-2≤i) (v : i<a) (o : T a (cut a c P (a+i)) a%2≠1) :
    (∃ t,y<t ∧ t<c-3 ∧ i=k a c+t) ∧
    Hall.F a c (cut a c P (a+i))%2=1 := by
  have := s.width; have := s.offset; have := s.even; have := s.odd; have ke : k a c = a+1-c := rfl
  have :=f.low;have :=f.odd;have :=f.span;have :=f.top;have :=f.oddB
  have :=f.pos;have :=f.before;have :=f.parity
  have near : Hall.L a c (cut a c P (a+i))=r := by
    unfold Hall.L
    rw [Gap.add _ (j:=2*a+r) (by omega) (by omega),
      popfull (r:=2*a+r) (by
        intro z j w
        obtain ⟨t,rfl⟩:=Nat.exists_eq_add_of_le j
        exact survives ((f.lowC _ (by omega)).mpr (by omega)) (by omega) (by omega)),
      pop0 (l:=2*a+r) (by
        intro z j w p
        obtain ⟨t,rfl⟩:=Nat.exists_eq_add_of_le (show 2*a≤z by omega)
        have :=(f.lowC _ (by omega)).mp p.1;omega)]
    omega
  rw [Hall.counts s,near] at o
  have n : Hall.F a c (cut a c P (a+i))%2=1 := by omega

  refine ⟨?_,n⟩
  by_cases w : a-2≤i
  · have eq : Hall.F a c (cut a c P (a+i))=Anchor.far a c P := by
      apply popEq;intro z l v;exact ⟨And.left,fun p=>⟨p,by have :=f.highC z l v p;unfold D;omega⟩⟩
    rw [eq,f.evenC] at n;contradiction
  obtain ⟨z,b,d,p⟩:=popPoint (show Hall.F a c (cut a c P (a+i))≠0 by omega)
  have := f.highC z b d p.1
  have := p.2;unfold D at this
  exact ⟨i-k a c,by omega,by omega,by omega⟩
theorem Rise.short (s : Size a c) (pl : ProtectedLaw a c) (f : Rise a c h y r P)
   (v : r<h) (l : y<t) (g : t<c-3) :
    won a c (cut a c P (a+(k a c+t))) := by
  have := s.width; have := s.offset; have := s.even; have := s.odd; have ke : k a c = a+1-c := rfl
  have :=f.low;have :=f.odd;have :=f.span;have :=f.top;have :=f.oddB
  have :=f.pos;have :=f.before;have :=f.parity
  let z:=a+(k a c+t)
  have ez : z=a+(k a c+t):=rfl
  have p : P z := f.stock _ (by omega) (by omega)
  have q := f.stock (a+k a c) (by omega) (by omega)
  have e : above a (duo a c P z (a+k a c))+2=above a P :=
    duoCount p q (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) c
  have := (f.counts s).2.1
  have d : ∀ x, duo a c P z (a+k a c) x → x<2*a+r := by
    intro x p
    have := f.roof x p.1.1;have := p.2; unfold D at this
    by_cases b : x<2*a
    · omega
    obtain ⟨i,rfl⟩:=Nat.exists_eq_add_of_le (show 2*a≤x by omega)
    have :=(f.lowC _ (by omega)).mp p.1.1;omega
  apply Hall.done (survives q (by omega) (by omega))
  change Loss a c off (duo a c P z (a+k a c))
  refine pl.odd (r:=r) (duoFrame f.toFrame (by omega) (by omega))
    (fun x p=>by have := d _ p;omega) f.pos (by omega) f.parity
    (fun i v=>(duoSame (by omega) (by omega) (by omega) (by omega)).mpr ((f.lowC _ (by omega)).mpr v))
    (fun p => Nat.lt_irrefl _ (d _ p)) ?_ (by omega) ?_
    ((duoSame (by omega) (by omega) (by omega) (by omega)).mpr (f.stock.high s (by omega) (by omega)))
    ((duoSame (by omega) (by omega) (by omega) (by omega)).mpr (f.stock.high s (by omega) (by omega))) ?_
  · unfold T
    rw [Gap.add _ (j:=2*a+r) (by omega) (by omega),
      pop0 (l:=2*a+r) (by intro x l r p;have :=d _ p;omega),
      popEq (Q:=P) (fun x j w=>(duoSame (by omega) (by omega) (by omega) (by omega))),f.count s (by omega) (by omega)]
    omega
  · unfold U;rw [popEq (Q:=P) (fun x j v=>(duoSame (by omega) (by omega) (by omega) (by omega)))]
    exact (f.counts s).1
  intro i b u w m
  by_cases j : h-2<i
  · exact False.elim (m _ (by omega) j ((duoSame (by omega) (by omega) (by omega) (by omega)).mpr f.guardB.1))
  by_cases o : i%2=1
  · exact o
  have k := f.start (a+(i-1)) (by omega) (by omega) (by omega)
  rw [show a+(i-1)+1=a+i by omega] at k
  exact False.elim (m _ (by omega) (by omega) ((duoSame (by omega) (by omega) (by omega) (by omega)).mpr (k.mpr w.1.1)))


#print axioms Rise.short
end
end NearPass.Switch.Rails
