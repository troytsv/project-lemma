import NearLineMiddleAnchorReserveTurn
namespace NearPass.Anchor.Reserve
open Interval NearRim Band Hall Switch
noncomputable section
variable {a c x y i j l r z p h b t w u v m e q d : Nat} {P Q : Board}
set_option maxHeartbeats 1000000

theorem Panel.slice (s : Size a c) (f : Panel a c r P)
    (l : 1≤i) (u : i<r) (g : (j=i+1 ∧ 3*a≤x) ∨ (j=i+2 ∧ x=a+i+1)) :
    Trim a c i j P (duo a c P (a+i) x) := by
  have := s.width; have := s.offset; have := s.even; have := s.odd; have ke : k a c = a+1-c := rfl
  have := f.pos;have := f.top
  refine ⟨duoFrame f.toFrame (by omega) (by omega),?_,?_,?_⟩
  · intro z d v;rw [duoBefore (by omega) (by omega)]
    apply and_congr_right;intro _;omega
  · intro z d v;rw [duoEq,f.row _ d v];unfold D;omega
  intro z p;have := p.1.2;unfold D at this;omega

theorem Stage.tagPair (s : Size a c) (f : Stage a c r u P)
    (extra : u≠r) :
    Stage a c (r-1) (r-1) (duo a c P (a+(r-1)) (3*a+u)) := by
  have := s.width; have := s.offset; have := s.even; have := s.odd; have ke : k a c = a+1-c := rfl
  have := f.pos;have := f.top
  have := f.mode
  apply f.moved s (j:=r) (by omega) (by omega) (by omega) rfl
    (f.toPanel.slice s (by omega) (by omega) (.inl (by omega))) (by omega) (.inl rfl)
    (by intro z d p;have := p.1.2;unfold D at this;omega) _ (by omega)
  obtain ⟨d,g⟩:=f.run
  let Q := duo a c P (a+(r-1)) (3*a+u)
  have b : Trace Q (3*a) (3*a+u) d := g.byEq (fun z l t=>by
    unfold Q;rw [duoEq];exact and_iff_left (by unfold D;omega))
  have m : ¬Q (3*a+u) := fun p=>p.2 (.inl rfl)
  have n : ¬Q (3*a+u+1) := fun p=>f.endD _ (by omega) p.1.1
  rcases show 3*a+(r-1)=3*a+u+1 ∨ 3*a+(r-1)=3*a+u+1+1 by omega with h|h
  · rw [h];exact ⟨_,.skip b m⟩
  rw [h];exact ⟨_,.skip (.skip b m) n⟩

theorem Stage.cutPair (s : Size a c) (f : Stage a c r u P)
    (l : 2≤t) (v : t<r) (e : t%2≠r%2) (g : t=r-1 → u=r)
    (run : Run P (3*a) (3*a+(t-1))) :
    Stage a c (t-1) (t-1) (duo a c P (a+(t-1)) (a+t)) := by
  have := s.width; have := s.offset; have := s.even; have := s.odd; have ke : k a c = a+1-c := rfl
  have := f.pos;have := f.top
  apply f.moved s (j:=t+1) (by omega) (by omega) (by omega) (by omega)
    (f.toPanel.slice s (by omega) (by omega) (.inr (by omega))) (by omega) (.inl rfl)
    (by intro z d p;have := p.1.2;unfold D at this;omega) _ (by omega)
  obtain ⟨m,b⟩:=run
  exact ⟨_,b.byEq (fun _ _ _=>by rw [duoEq]; exact and_iff_left (by unfold D;omega))⟩

theorem Stage.cutSingle (s : Size a c) (f : Stage a c r u P)
    (l : 2≤t) (v : t<r) (e : t%2≠r%2) (g : t=r-1 → u=r)
    (run : Run P (3*a) (3*a+(t-2))) (p : P (3*a+(t-2))) :
    Stage a c t (t-2) (duo a c P (a+t) (3*a+(t-1))) := by
  have := s.width; have := s.offset; have := s.even; have := s.odd; have ke : k a c = a+1-c := rfl
  have := f.pos;have := f.top
  apply f.moved s (j:=t+1) (by omega) (by omega) (by omega) (by omega)
    (f.toPanel.slice s (by omega) (by omega) (.inl (by omega))) (by omega)
    (.inr ⟨by omega,by omega,⟨⟨p,by unfold D;omega⟩,by unfold D;omega⟩⟩) _ _ (by omega)
  · intro z d p;have := p.1.2;have w:=p.2;unfold D at this w;omega
  obtain ⟨m,b⟩:=run
  exact ⟨_,b.byEq (fun _ _ _=>by rw [duoEq]; exact and_iff_left (by unfold D;omega))⟩
end
end NearPass.Anchor.Reserve
