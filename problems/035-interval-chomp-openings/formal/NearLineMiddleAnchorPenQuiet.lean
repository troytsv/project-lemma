import NearLineMiddleAnchorPenActiveZero
namespace NearPass.Anchor.Pen
open Interval NearRim Band Hall Two
noncomputable section
variable {a c x y i j l r z p h b t w u v m e : Nat} {P Q : Board}
set_option maxHeartbeats 1000000

theorem Shell.trim (s : Size a c) (f : Shell a c l P)
    (p : P z) (q : P y) (n : y≠z) (d : 2*a+(c-3)≤z) (r : z<3*a-2)
    (u : 2*a+(c-3)≤y) (v : y<3*a-2)
    (edge : duo a c P z y (2*a+(c-3)) → duo a c P z y (2*a+(c-2)))
    (top : duo a c P z y (2*a+k a c+1) → duo a c P z y (3*a-4) → duo a c P z y (3*a-5))
    (bound : ∀ i, duo a c P z y i → i<3*a-2) : Quiet a c l (duo a c P z y) := by
  have := s.width; have := s.offset; have := s.even; have := s.odd; have ke : k a c = a+1-c := rfl
  have := f.low; have := f.hi; have := f.odd
  have t := duoCount (a:=a) p q n.symm d r u v (by omega) c
  have := f.tail
  refine ⟨⟨duoFrame f.toFrame (by omega) (by omega),f.low,f.hi,f.odd,?_,?_⟩,by omega,edge,top,bound⟩
  · intro i b; rw [duoSame (by omega) (by omega) (by omega) (by omega)];exact f.second _ b
  intro i b;rw [duoSame (by omega) (by omega) (by omega) (by omega)];exact f.front _ b

theorem Quiet.move (s : Size a c) (f : Quiet a c l P)
    (p : P z) (d : 2*a+(c-3)≤z) : Answer a c (fun Q => Quiet a c l Q) (cut a c P z) := by
  have := s.width; have := s.offset; have := s.even; have := s.odd; have ke : k a c = a+1-c := rfl
  have := f.low; have := f.hi; have := f.odd
  have b := f.bound z p
  obtain ⟨y,u,v,q,n,e,g⟩ := safeMate (u:=3*a-5) (v:=3*a-4)
    s (by omega) (by omega) (by omega) (by omega) (by omega) f.even p d b
  refine .inr ⟨y,survives q n (by omega),f.shell.trim s p q n d b u v ?_ ?_
    (fun i p => f.bound _ p.1.1)⟩
  · intro h;rw [show 2*a+(c-2)=2*a+(c-3)+1 by omega]
    exact e h.1.1 (by rw [show 2*a+(c-3)+1=2*a+(c-2) by omega];exact f.edge h.1.1) h
  intro j h; exact g h.1.1 (f.top j.1.1 h.1.1) h

theorem quiet (s : Size a c) (ll : LowLaw a c) (hl : HighLaw a c) (hh : HallLaw a c)
    (sl : ShortLaw a c) (tl : TwoRowsLaw a c) (ol : OriginLaw a c)
    (g : Quiet a c l P) : Loss a c off P := by
  have := s.width; have := s.offset; have := s.even; have := s.odd; have ke : k a c = a+1-c := rfl
  apply solve (Quiet a c l) _ g
  intro Q f
  have := f.low;have := f.hi;have := f.odd
  refine ⟨fun z p => by have := f.bound _ p;omega,f.shell.noA s ll hl,?_⟩
  intro z b p
  by_cases h : z<2*a
  · exact .inl (f.shell.moveB s ll hl hh sl tl ol (fun _ => f.bound) b h p)
  by_cases e : z=2*a
  · subst z
    exact .inl (f.shell.first s tl (x:=l+1) (by omega) (by omega) (by omega) (by omega) (by omega)
      (fun i q r => by have := f.bound _ q;omega))
  by_cases d : z<2*a+(c-3)
  · exact .inl (f.shell.earlyC s ll (by omega) d p)
  exact f.move s p (by omega)

#print axioms quiet

end
end NearPass.Anchor.Pen
