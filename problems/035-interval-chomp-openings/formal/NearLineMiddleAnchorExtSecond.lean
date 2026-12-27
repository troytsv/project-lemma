import NearLineMiddleAnchorExtOne
namespace NearPass.Anchor.Spine
open Interval NearRim Band
noncomputable section
variable {a c x y i j l r z p h b t u v m e : Nat} {P Q : Board}
set_option maxHeartbeats 1000000


theorem Second.alignedB (s : Size a c) (f : Second a c y r P) :
    pairs P a (a+y) := by
  have := s.width; have := s.offset; have := s.even; have := s.odd; have ke : k a c = a+1-c := rfl
  have := f.low; have := f.le; have := f.top; have := f.even; have := f.evenR
  intro i b v o
  by_cases j : i=a
  · subst i; exact iff_of_true (f.prefixB 0 (by omega)) (f.prefixB 1 (by omega))
  by_cases e : i=a+(y-2)
  · subst i
    rw [show a+(y-2)+1=a+(y-1) by omega]
    exact iff_of_true f.pre.1 f.pre.2
  exact f.aligned _ (by omega) (by omega) (by omega)

theorem Second.counts (s : Size a c) (f : Second a c y r P) :
    U a P (c-2)%2=1 ∧ above a P%2=0 := by
  have := s.width; have := s.offset; have := s.even; have := s.odd; have ke : k a c = a+1-c := rfl
  have := f.low; have := f.le; have := f.top; have := f.even; have := f.evenR
  have n := (f.alignedB s).even (by omega)
  have e := f.shifted.even (by omega)
  have g : pop P a (a+(c-3))%2=0 := by
    rw [Gap.add _ (j:=a+(y+1)) (by omega) (by omega),
      Gap.add _ (r:=a+(y+1)) (j:=a+y) (by omega) (by omega),
      pop0 (l:=a+y) (by intro t j v; rw [show t=a+y by omega]; exact f.gap)]
    omega
  unfold U above; constructor
  · rw [Gap.add _ (j:=a+(c-3)) (by omega) (by omega),
      popfull (l:=a+(c-3)) (fun z j r => by rw [show z=a+(c-3) by omega]; exact f.stock.edge s)]
    omega
  rw [Gap.add _ (j:=a+(c-3)) (by omega) (by omega)]
  have := f.stock.even s
  omega

theorem Second.lowOdd (s : Size a c) (f : Second a c y r P)
    (l : y<i) (v : i≤c-2) (w : U a P i%2=1) : i%2=0 := by
  have := s.width; have := s.offset; have := s.even; have := s.odd; have ke : k a c = a+1-c := rfl
  have := f.low; have := f.le; have := f.top; have := f.even; have := f.evenR
  by_cases e : i%2=0
  · exact e
  have n := (f.alignedB s).even (by omega)
  have d : pop P (a+(y+1)) (a+i)%2=0 :=
    (f.shifted.sub (Nat.le_refl _) (by omega) rfl).even (by omega)
  unfold U at w
  rw [Gap.add _ (j:=a+(y+1)) (by omega) (by omega),
    Gap.add _ (r:=a+(y+1)) (j:=a+y) (by omega) (by omega),
    pop0 (l:=a+y) (by intro t j v; rw [show t=a+y by omega]; exact f.gap)] at w
  omega

theorem Second.change (s : Size a c) (f : Second a c y r P) (d : r=y) :
    First a c (y-1) (duo a c P (a+(y-1)) (3*a+(y-2))) := by
  have := s.width; have := s.offset; have := s.even; have := s.odd; have ke : k a c = a+1-c := rfl
  have := f.low; have := f.le; have := f.top; have := f.even; have := f.evenR
  have m : secondPoint a (y-1) (3*a+(y-2)) := .inr (by omega)
  have t := f.toPacket.drop s (by omega) (by omega) (by omega) m (by unfold secondPoint at m; omega)
  refine t.one (by omega) (by omega) (by omega) ?_ ⟨3*a+(y-2),by omega,by omega,by omega,?_,fun p => p.2 (.inl rfl),by intro i j k; omega⟩
  · intro z j v o
    by_cases b : z=a+(y-1)
    · subst z
      rw [show a+(y-1)+1=a+y by omega]
      exact iff_of_false (fun p => p.1.2 (.inl rfl)) (fun p => f.gap p.1.1)
    rw [duoSame (by omega) (by omega) (by omega) (by omega),
        duoSame (by omega) (by omega) (by omega) (by omega)]
    exact f.shifted _ (by omega) v (by omega)
  exact (f.strip.sub (Nat.le_refl _) (by omega) rfl).byEq (by omega) (fun z j v =>
    (f.toPacket.afterD s (by omega) (by omega) (by omega) m j (by omega)).trans
      (and_iff_left (by omega)))

theorem Second.shorter (s : Size a c) (f : Second a c y r P)
    (l : 2≤i) (u : i+1<r) (v : i+1<y-1) (e : i%2=0) :
    Second a c y i (duo a c P (a+i) (a+i+1)) := by
  have := s.width; have := s.offset; have := s.even; have := s.odd; have ke : k a c = a+1-c := rfl
  have := f.low; have := f.le; have := f.top; have := f.even; have := f.evenR
  have t := f.toPacket.drop (j:=a+i+1) s (by omega) (by omega) (by omega) (.inl rfl) (by omega)
  refine ⟨t.toFrame,l,by omega,f.top,f.even,e,t.high,t.prefixB,t.lowC,t.highC,t.evenC,t.roof,fun p => f.gap p.1.1,fun p => p.1.2 (.inl rfl),
    f.aligned.drop (i:=a+i) (by omega) (fun z l r => duoBefore (by omega) (by omega)) (by omega),
    ⟨(duoSame (by omega) (by omega) (by omega) (by omega)).mpr f.pre.1,
     (duoSame (by omega) (by omega) (by omega) (by omega)).mpr f.pre.2⟩,
    f.shifted.byEq (by omega) (fun z j w => duoSame (by omega) (by omega) (by omega) (by omega)),?_,
    fun _ => by omega⟩
  exact (f.strip.sub (Nat.le_refl _) (by omega) rfl).byEq (by omega) (fun z j v =>
    (f.toPacket.afterD s (by omega) (by omega) (by omega) (.inl rfl) j (by omega)).trans
      (and_iff_left (by omega)))

theorem Second.outer (s : Size a c) (f : Second a c y r P)
    (l : 2*a+k a c≤z) (v : z<3*a+min r (y-2)) (p : P z) :
    Hall.Answer a c (Family a c) (cut a c P z) := by
  have := s.width; have := s.offset; have := s.even; have := s.odd; have ke : k a c = a+1-c := rfl
  have := f.low; have := f.le; have := f.top; have := f.even; have := f.evenR
  apply packetOuter s f.toPacket (by omega) (by omega) (by omega) f.strip _ l v p
  intro i j l u v m g d
  refine .inr ⟨y,r,g.toFrame,f.low,f.le,f.top,f.even,f.evenR,g.high,g.prefixB,g.lowC,g.highC,g.evenC,g.roof,fun p => f.gap p.1.1,fun p => f.first p.1.1,
    f.aligned.byEq (by omega) (fun z j w => duoSame (by omega) (by omega) (by omega) (by omega)),
    ⟨(duoSame (by omega) (by omega) (by omega) (by omega)).mpr f.pre.1,
     (duoSame (by omega) (by omega) (by omega) (by omega)).mpr f.pre.2⟩,
    f.shifted.byEq (by omega) (fun z j w => duoSame (by omega) (by omega) (by omega) (by omega)),
    d,fun h => ⟨(duoSame (by omega) (by omega) (by omega) (by omega)).mpr (f.tail h).1,
      fun p => (f.tail h).2 p.1.1⟩⟩

theorem Second.special (s : Size a c) (f : Second a c y r P)
    (d : r=y) (v : z=a+(y-1) ∨ z=3*a+(y-2)) :
    Hall.Answer a c (Family a c) (cut a c P z) := by
  have := s.width; have := s.offset; have := s.even; have := s.odd; have ke : k a c = a+1-c := rfl
  have := f.low; have := f.le; have := f.top; have := f.even; have := f.evenR
  rcases v with rfl|rfl
  · exact .inr ⟨_,⟨(f.tail d).1,by unfold D; omega⟩,.inl ⟨_,f.change s d⟩⟩
  refine .inr ⟨_,survives f.pre.2 (by omega) (by omega),.inl ⟨y-1,?_⟩⟩
  change First a c (y-1) (duo a c P (3*a+(y-2)) (a+(y-1)))
  rw [swapped]; exact f.change s d

end
end NearPass.Anchor.Spine
