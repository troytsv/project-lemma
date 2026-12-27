import NearLineMiddleAnchorPenQuiet
namespace NearPass.Anchor.Pen
open Interval NearRim Band Hall Two
noncomputable section
variable {a c x y i j l r z p h b t w u v m e : Nat} {P Q : Board}
set_option maxHeartbeats 1000000

theorem Active.clear (s : Size a c) (f : Active a c l i P)
    (p : P z) (d : 2*a+(c-3)≤z) (r : z<3*a) :
    ∃ y, cut a c P z y ∧ Quiet a c l (duo a c P z y) := by
  have := s.width; have := s.offset; have := s.even; have := s.odd; have ke : k a c = a+1-c := rfl
  have := f.low; have := f.hi; have := f.odd
  have := f.left;have := f.right;have := f.parity
  have yes : ∀ z, 2*a+(c-3)≤z → z<2*a+i → P z := by
    intro z b u;obtain ⟨x,rfl⟩ := Nat.exists_eq_add_of_le (by omega : 2*a≤z)
    exact (f.tail _ (by omega) (by omega)).mpr (by omega)
  have v : z<3*a-2 := by have := (f.shell s).bound z p;omega
  obtain ⟨y,h,b,n,e,g⟩ : ∃ y, 2*a+(c-3)≤y ∧ y≤2*a+k a c+1 ∧ y≠z ∧
      (z=2*a+(c-2) ∨ y=2*a+(c-2) → z=2*a+(c-3) ∨ y=2*a+(c-3)) ∧
      (z=3*a-5 → y=2*a+k a c+1) ∧ y≠3*a-5 := by
    by_cases x : z=2*a+(c-2)
    · exact ⟨2*a+(c-3),by omega,by omega,by omega,by omega,by omega,by omega⟩
    by_cases u : z=3*a-5
    · exact ⟨2*a+k a c+1,by omega,by omega,by omega,by omega,by omega,by omega⟩
    by_cases v : z=2*a+(c-1)
    · exact ⟨2*a+c,by omega,by omega,by omega,by omega,by omega,by omega⟩
    exact ⟨2*a+(c-1),by omega,by omega,by omega,by omega,by omega,by omega⟩
  have q := yes y h (by omega)
  refine ⟨_,survives q n (by omega),(f.shell s).trim s p q n d v h (by omega) ?_ ?_ ?_⟩
  · intro j
    have := (duoBefore (by omega) (by omega)).mp j;have := g.2
    exact (duoSame (by omega) (by omega) (by omega) (by omega)).mpr (yes _ (by omega) (by omega))
  · intro j m
    have := (duoBefore (by omega) (by omega)).mp j
    have := g.1;have := g.2
    exact (duoSame (by omega) (by omega) (by omega) (by omega)).mpr ((f.shell s).top j.1.1 m.1.1)
  intro x j
  have := (f.shell s).bound x j.1.1;have := j.2;unfold D at this;omega

theorem Active.crown (s : Size a c) (f : Active a c l i P)
    (p : P z) (h : 3*a≤z) : Answer a c (Active a c l i) (cut a c P z) := by
  have := s.width; have := s.offset; have := s.even; have := s.odd; have ke : k a c = a+1-c := rfl
  have := f.low; have := f.hi; have := f.odd
  have := f.left;have := f.right;have := f.parity
  have u := (f.bound z p h).2
  obtain ⟨y,v,b,q,n⟩ := popOther h u p f.even
  have m := duoCount (a:=a) p q n.symm h u v b (by omega) c
  have := f.even
  refine .inr ⟨_,survives q n (by omega),⟨⟨duoFrame f.toFrame (by omega) (by omega),
    f.low,f.hi,f.odd,?_,?_⟩,f.left,f.right,f.parity,?_,by change pop (duo a c P z y) _ _%2=0;omega,
    fun z p => f.bound _ p.1.1⟩⟩
  · intro j n;exact (duoSame (by omega) (by omega) (by omega) (by omega)).trans (f.second _ n)
  · intro j n;exact (duoSame (by omega) (by omega) (by omega) (by omega)).trans (f.front _ n)
  intro j n g; exact (duoSame (by omega) (by omega) (by omega) (by omega)).trans (f.tail _ n g)

theorem active (s : Size a c) (ll : LowLaw a c) (hl : HighLaw a c) (hh : HallLaw a c)
    (sl : ShortLaw a c) (tl : TwoRowsLaw a c) (ol : OriginLaw a c)
    (g : Active a c l i P) : Loss a c off P := by
  have := s.width; have := s.offset; have := s.even; have := s.odd; have ke : k a c = a+1-c := rfl
  apply solve (Active a c l i) _ g
  intro Q f
  have := f.low;have := f.hi;have := f.odd;have := f.right
  have j := f.shell s
  refine ⟨fun z p => by have := j.bound _ p;omega,j.noA s ll hl,?_⟩
  intro z b p
  by_cases h : z<2*a
  · have no : ¬Q (3*a-3) := by
      rw [show 3*a-3=2*a+(a-3) by omega,f.tail _ (by omega) (by omega)];omega
    exact .inl (j.moveB s ll hl hh sl tl ol (fun p => False.elim (no p)) b h p)
  by_cases e : z=2*a
  · subst z
    by_cases d : l=1
    · by_cases e : i=a-4
      · exact .inl (f.lastGap s tl d e)
      exact .inl (f.firstGap s tl d (by omega))
    exact .inl (j.first s tl (x:=c-4) (by omega) (by omega) (by omega) (by omega) (by omega)
      (fun i q r => by have := f.bound _ q r;omega))
  by_cases d : z<2*a+(c-3)
  · exact .inl (j.earlyC s ll (by omega) d p)
  by_cases t : z<3*a
  · obtain ⟨y,q,r⟩ := f.clear s p (by omega) t
    exact .inl (done q (quiet s ll hl hh sl tl ol r))
  exact f.crown s p (by omega)

theorem law (s : Size a c) (ll : LowLaw a c) (hl : HighLaw a c) (hh : HallLaw a c)
    (sl : ShortLaw a c) (tl : TwoRowsLaw a c) (ol : OriginLaw a c) : Law a c :=
  ⟨quiet s ll hl hh sl tl ol,active s ll hl hh sl tl ol,corner s ll hl hh sl tl ol⟩

#print axioms active
#print axioms law

end
end NearPass.Anchor.Pen
