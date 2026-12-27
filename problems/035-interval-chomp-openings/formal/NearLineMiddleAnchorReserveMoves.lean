import NearLineMiddleAnchorReserveSlice
namespace NearPass.Anchor.Reserve
open Interval NearRim Band Hall Switch
noncomputable section
variable {a c x y i j l r z p h b t w u v m e q d : Nat} {P Q : Board}
set_option maxHeartbeats 1000000

theorem Stage.extra (s : Size a c) (f : Stage a c r u P)
    (n : u≠r) (e : z=a+(r-1) ∨ z=3*a+u) :
    Hall.Answer a c (Family a c) (cut a c P z) := by
  have := s.width; have := s.offset; have := s.even; have := s.odd; have ke : k a c = a+1-c := rfl
  have := f.pos;have := f.top
  obtain h|⟨d,w,p⟩:=f.mode
  · contradiction
  rcases e with rfl|rfl
  · exact .inr ⟨_,⟨p,by unfold D;omega⟩,_,_,f.tagPair s n⟩
  refine .inr ⟨a+(r-1),survives (f.prefixB _ (by omega)) (by omega) (by omega),r-1,r-1,?_⟩
  change Stage a c (r-1) (r-1) (duo a c P (3*a+u) (a+(r-1)))
  rw [swapped];exact f.tagPair s n

theorem Stage.opposite (s : Size a c) (f : Stage a c r u P)
    (l : 2≤t) (v : t<r) (e : t%2≠r%2) :
    Hall.Answer a c (Family a c) (cut a c P (a+t)) := by
  have := s.width; have := s.offset; have := s.even; have := s.odd; have ke : k a c = a+1-c := rfl
  have := f.pos;have := f.top
  by_cases g : t=r-1 ∧ u≠r
  · exact f.extra s g.2 (.inl (by omega))
  have m := f.mode
  have b : t=r-1 → u=r := by omega
  obtain ⟨d,n⟩:=f.run
  rcases n.trim (i:=3*a+(t-1)) (by omega) (by omega) with w|⟨x,_,_,_,_,q,p,h⟩
  · exact again (f.prefixB (t-1) (by omega)) (f.prefixB t v) (by omega) (by omega) (by omega)
      (.inr rfl) ⟨_,_,f.cutPair s l v e b ⟨_,w⟩⟩
  rw [show 3*a+(t-1)-1=3*a+(t-2) by omega] at p q
  exact .inr ⟨_,⟨h,by unfold D;omega⟩,_,_,f.cutSingle s l v e b ⟨_,q⟩ p⟩

theorem Stage.dim (s : Size a c) (f : Stage a c r u P)
    (l : 3*a≤z) (d : z<3*a+u) (p : P z) :
    Hall.Answer a c (Family a c) (cut a c P z) := by
  have := s.width; have := s.offset; have := s.even; have := s.odd; have ke : k a c = a+1-c := rfl
  have := f.pos;have := f.top
  have g := f.mode
  obtain ⟨m,n⟩:=f.run
  obtain ⟨i,b,v,q,t,w,k'⟩:=n.partner l d p
  let Q := duo a c P i (i+1)
  have eq : ∀ j,j<3*a → (Q j ↔ P j) := fun _ _=>duoSame (by omega) (by omega) (by omega) (by omega)
  have a' : Panel a c r Q := by
    refine ⟨duoFrame f.toFrame (by omega) (by omega),f.pos,f.top,
      f.high.same (fun _ _ _=>eq _ (by omega)),fun _ _=>(eq _ (by omega)).mpr (f.prefixB _ (by omega)),
      fun m p=>f.gap m p.1.1,?_,fun z d l=>(eq _ l).trans (f.row _ d l),fun z p=>f.roof _ p.1.1⟩
    intro j h u;unfold U;rw [popEq (Q:=P) (fun _ _ _=>eq _ (by omega))]
    exact f.balance _ h (u.imp id (fun g p=>g ((eq _ (by omega)).mpr p)))
  apply again q t (by omega) (by omega) (by omega) w
  refine ⟨r,u,a',?_,fun z b p=>f.endD _ b p.1.1,
    ⟨_,k' Q (fun _ _ _=>duoBefore (by omega) (by omega))⟩,?_⟩
  · rcases f.mode with y|⟨g,h,p⟩
    · exact .inl y
    exact .inr ⟨g,h,(duoSame (by omega) (by omega) (by omega) (by omega)).mpr p⟩
  rintro w ⟨g,p,d⟩
  have hi : w≤c-3 := by
    apply Classical.byContradiction;intro k
    exact d _ f.top (by omega) (a'.high.edge s)
  exact f.test _ ⟨g,p.1.1,fun _ u k p=>d _ u k ((eq _ (by omega)).mpr p)⟩

theorem Stage.fourth (s : Size a c) (f : Stage a c r u P)
    (l : 3*a≤z) (p : P z) : Hall.Answer a c (Family a c) (cut a c P z) := by
  by_cases d : z<3*a+u
  · exact f.dim s l d p
  have := f.roof z p
  have m : z≤3*a+u := by apply Classical.byContradiction;intro h;exact f.endD z (by omega) p
  exact f.extra s (by omega) (.inr (by omega))
end
end NearPass.Anchor.Reserve
