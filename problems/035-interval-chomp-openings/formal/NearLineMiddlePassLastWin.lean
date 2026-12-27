import NearLineMiddlePassLast
namespace NearPass.Band
open Interval NearRim
noncomputable section
variable {a c x y i j l r z : Nat} {P Q : Board}
set_option maxHeartbeats 1300000

theorem Last.lowPair (s : Size a c) (f : Last a c P) (l : a+1≤i) (u : i+1<a+(c-3))
    (e : i%2=(a+1)%2) : Last a c (duo a c P i (i+1)) := by
  have := s.width;have := s.offset;have := s.even
  refine ⟨duoFrame f.frame (by omega) (by omega),
    ⟨⟨f.base,by unfold D;omega⟩,by unfold D;omega⟩,
    f.low.drop (by omega) (fun _ _ _=>duoBefore (by omega) (by omega)) e,fun p=>f.gap p.1.1,
    fun z d j=>⟨⟨f.endB _ d j,by unfold D;omega⟩,by unfold D;omega⟩,fun p=>f.miss p.1.1,
    ⟨⟨f.zero,by unfold D;omega⟩,by unfold D;omega⟩,
    ⟨⟨f.top,by unfold D;omega⟩,by unfold D;omega⟩,
    f.one.restrict (i:=i+a) (by omega) ?_ (by omega),fun z t=>f.bound z t.1.1⟩
  intro z d j;rw [duoEq];exact and_congr_right (fun _=>by unfold D;omega)

theorem Last.topPair (s : Size a c) (f : Last a c P) (l : 2*a+1≤i) (u : i+1<2*a+(c-3))
    (e : i%2=(2*a+1)%2) : Last a c (duo a c P i (i+1)) := by
  have := s.width;have := s.offset;have := s.even
  refine ⟨duoFrame f.frame (by omega) (by omega),
    ⟨⟨f.base,by unfold D;omega⟩,by unfold D;omega⟩,
    f.low.byEq (by omega) (fun _ _ _=>duoSame (by omega) (by omega) (by omega) (by omega)),
    fun p=>f.gap p.1.1,fun z d j=>⟨⟨f.endB _ d j,by unfold D;omega⟩,by unfold D;omega⟩,
    fun p=>f.miss p.1.1,
    ⟨⟨f.zero,by unfold D;omega⟩,by unfold D;omega⟩,
    ⟨⟨f.top,by unfold D;omega⟩,by unfold D;omega⟩,
    f.one.drop (by omega) (fun _ _ _=>duoBefore (by omega) (by omega)) e,fun z t=>f.bound z t.1.1⟩

theorem Last.win (s : Size a c) (hl : HighLaw a c) (hall : HallLaw a c)
    (f : Last a c P) : Loss a c off P := by
  have := s.width;have := s.offset;have := s.even
  induction v : count P (3*a) using Nat.strongRecOn generalizing P with
  | ind n ih =>
    have step (i : Nat) (p : P i) (q : P (i+1)) (t : Last a c (duo a c P i (i+1))) :
        pair a c P i (i+1) := by
      have l := dropSize a c p (3*a) (by have := f.bound _ p;omega)
      have u := dropSize a c (survives (a:=a) (c:=c) (x:=i) q (by omega) (by omega))
        (3*a) (by have := f.bound _ q;omega)
      exact both p q (by omega) (by omega) (by omega) (ih _ (Nat.lt_trans u (v ▸ l)) t rfl)
    refine .all (fun t=>t) ?_
    intro x p
    suffices ∃ y, goodAt a c off (cut a c P x) y by
      obtain ⟨_,q,r⟩ := this;exact .pick q r
    by_cases l : x<a
    · have w : ¬goodAt a c off P x := by
        apply Hall.classify s (lowLaw s) hl f.frame _ _ x l
        · rintro i _ ⟨_,_,⟨_,b,_,m,o⟩|⟨_,_,_,j⟩⟩
          · exact m.2 0 (by omega) f.base
          exact f.miss j
        intro _ _ h
        obtain ⟨b,_,m,o,_⟩ := h.minOdd
        exact m.2 0 (by omega) f.base
      exact Classical.byContradiction (fun no=>w ⟨p,recursion.mpr ⟨fun f=>f,no⟩⟩)
    have := f.bound x p
    have e : x≠a+(c-3) := fun u=>f.gap (u ▸ p)
    have d : x≠2*a-1 := fun u=>f.miss (u ▸ p)
    by_cases u : x=a
    · subst x;exact ⟨_,(f.final s hl).1⟩
    by_cases t : x=3*a-2
    · subst x;exact ⟨_,(f.final s hl).2⟩
    by_cases q : x=2*a
    · subst x;exact ⟨_,(f.center s hall (x:=a+(c-2)) (by omega) (by omega)).2⟩
    by_cases h : x<a+(c-3)
    · obtain ⟨i,l,r,w,g,k,j⟩ := f.low.mate p (by omega) h (by omega)
      have m := step i g k (f.lowPair s l r w)
      rcases j with rfl|rfl
      · exact ⟨_,m.1⟩
      exact ⟨_,m.2⟩
    by_cases r : x<2*a
    · exact ⟨_,(f.center s hall (x:=x) (by omega) (by omega)).1⟩
    obtain ⟨i,l,r,w,g,k,j⟩ := f.one.mate p (by omega) (by omega) (by omega)
    have m := step i g k (f.topPair s l r w)
    rcases j with rfl|rfl
    · exact ⟨_,m.1⟩
    exact ⟨_,m.2⟩

theorem lastB (s : Size a c) (hl : HighLaw a c) (hall : HallLaw a c)
    (f : Frame a c P) (b : rowBC a c P) (p : P (3*a-2)) :
    goodAt a c off (cut a c P (2*a-1)) (a+(c-3)) := by
  have := s.width;have := s.offset;have := s.even
  refine ⟨survives (b _ (by omega) (by omega)) (by omega) (by omega),?_⟩
  apply Last.win s hl hall
  refine ⟨duoFrame f (by omega) (by omega),?_,?_,fun h=>h.2 (.inl rfl),?_,
    fun h=>h.1.2 (.inl rfl),?_,⟨⟨p,by unfold D;omega⟩,by unfold D;omega⟩,?_,?_⟩
  · exact ⟨⟨b _ (by omega) (by omega),by unfold D;omega⟩,by unfold D;omega⟩
  · intro z l r e
    exact iff_of_true ⟨⟨b _ (by omega) (by omega),by unfold D;omega⟩,by unfold D;omega⟩
      ⟨⟨b _ (by omega) (by omega),by unfold D;omega⟩,by unfold D;omega⟩
  · intro z l r;exact ⟨⟨b _ (by omega) (by omega),by unfold D;omega⟩,by unfold D;omega⟩
  · exact ⟨⟨b _ (by omega) (by omega),by unfold D;omega⟩,by unfold D;omega⟩
  · intro z l r e
    exact iff_of_true ⟨⟨b _ (by omega) (by omega),by unfold D;omega⟩,by unfold D;omega⟩
      ⟨⟨b _ (by omega) (by omega),by unfold D;omega⟩,by unfold D;omega⟩
  intro z h;have := h.2;have := h.1.2;unfold D at *;omega

#print axioms lastB

end
end NearPass.Band
