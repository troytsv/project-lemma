import NearLineEdgeHingePacket
namespace NearPass.Hinge.Parcel
open Interval NearRim Band Anchor
noncomputable section
variable {a c x y i j l r z p h b t u v m e : Nat} {P Q : Board}
set_option maxHeartbeats 1200000



theorem One.shorter (s : Size a c) (f : One a c h b P) (l : 0<i) (v : i<h)
    (o : i%2=1) (g : Domino P (3*a) (3*a+i)) :
    One a c i b (duo a c P (a+i) (a+i+1)) := by
  have := s.width; have := s.offset; have := s.even; have := s.odd; have ke : k a c = a+1-c := rfl
  have := f.low; have := f.top; have := f.odd;have :=f.stock.odd;have :=f.stock.stop
  refine (f.toPacket.drop (j:=a+i+1) s f.top l v (.inl rfl) (by omega)).one l (by omega) o ?_ ?_
  · exact ((f.bp s).sub (by omega) (by omega) (by omega)).drop (i:=a+i)
      (by omega) (fun z l r => duoBefore (by omega) (by omega)) (by omega)
  exact g.copy (by omega) (fun z j r =>
    (f.toPacket.afterD s (by omega) l v (.inl rfl) j r).trans (and_iff_left (by omega)))

theorem One.change (s : Size a c) (f : One a c h b P) (l : 2≤i) (v : i<h)
    (o : i%2=0) (g : P (3*a+(i-1))) (w : pairs P (3*a) (3*a+i)) :
    Second a c i i b (duo a c P (a+i) (3*a+(i-1))) := by
  have := s.width; have := s.offset; have := s.even; have := s.odd; have ke : k a c = a+1-c := rfl
  have := f.low; have := f.top; have := f.odd;have :=f.stock.odd;have :=f.stock.stop
  have u := f.toPacket.drop (j:=3*a+(i-1)) s f.top (by omega) v (.inr rfl) (by omega)
  have d : ¬duo a c P (a+i) (3*a+(i-1)) (a+i) := fun p => p.1.2 (.inl rfl)
  refine u.two l (by omega) (by omega) o o d d ?_ ⟨u.prefixB _ (by omega),u.prefixB _ (by omega)⟩
    ?_ ?_ (fun _ => ⟨?_,fun p => p.2 (.inl rfl)⟩)
  · intro z j t e
    obtain ⟨b,rfl⟩ := Nat.exists_eq_add_of_le (show a≤z by omega)
    rw [Nat.add_assoc]; exact iff_of_true (u.prefixB _ (by omega)) (u.prefixB _ (by omega))
  · exact ((f.bp s).sub (by omega) (by omega) (by omega)).byEq (by omega)
      (fun z j r => duoSame (by omega) (by omega) (by omega) (by omega))
  · exact (w.sub (Nat.le_refl _) (by omega) rfl).byEq (by omega) (fun z j r =>
      (f.toPacket.afterD s (by omega) (by omega) v (.inr rfl) j (by omega)).trans
        (and_iff_left (by omega)))
  have e := w (3*a+(i-2)) (by omega) (by omega) (by omega)
  rw [show 3*a+(i-2)+1=3*a+(i-1) by omega] at e
  exact (f.toPacket.afterD s (by omega) (by omega) v (.inr rfl) (by omega) (by omega)).mpr
    ⟨e.mpr g,by omega⟩
theorem Packet.count (s : Size a c) (f : Packet a c r b P)
    (_d : r≤c-3) (b : i≤c-2) :
    pop P (2*a) (2*a+i)=min r i := by
  have := s.width; have := s.offset; have := s.even; have := s.odd; have ke : k a c = a+1-c := rfl
  rw [Gap.add _ (j:=2*a+min r i) (by omega) (by omega),
    popfull (by intro z l v; obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le l; exact (f.lowC _ (by omega)).mpr (by omega)),
    pop0 (l:=2*a+min r i) (by
      intro z l v p
      obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (show 2*a≤z by omega)
      have := (f.lowC _ (by omega)).mp p; omega)]
  omega
theorem Second.alignedB (s : Size a c) (f : Second a c y r b P) :
    pairs P a (a+y) := by
  have := s.width; have := s.offset; have := s.even; have := s.odd; have ke : k a c = a+1-c := rfl
  have := f.low; have := f.le; have := f.top; have := f.even; have := f.evenR; have := f.stock.stop; have := f.limit; have := f.stock.odd
  intro i b v o
  by_cases j : i=a
  · subst i; exact iff_of_true (f.prefixB 0 (by omega)) (f.prefixB 1 (by omega))
  by_cases e : i=a+(y-2)
  · subst i
    rw [show a+(y-2)+1=a+(y-1) by omega]
    exact iff_of_true f.pre.1 f.pre.2
  exact f.aligned _ (by omega) (by omega) (by omega)

theorem Second.counts (s : Size a c) (f : Second a c y r b P) :
    U a P (c-2)%2=1 ∧ above a P%2=0 := by
  have := s.width; have := s.offset; have := s.even; have := s.odd; have ke : k a c = a+1-c := rfl
  have := f.low; have := f.le; have := f.top; have := f.even; have := f.evenR; have := f.stock.stop; have := f.limit; have := f.stock.odd
  have n := (f.alignedB s).even (by omega)
  have e := f.shifted.even (by omega)
  have p : pop P a (a+b)%2=0 := by
    rw [Gap.add _ (j:=a+(y+1)) (by omega) (by omega),
      Gap.add _ (r:=a+(y+1)) (j:=a+y) (by omega) (by omega),
      pop0 (l:=a+y) (by intro t j v; rw [show t=a+y by omega]; exact f.gap)]
    omega
  have := f.stock.even s;have :=f.stock.upper s
  unfold U above
  rw [Gap.add _ (r:=2*a) (j:=a+(c-2)) (by omega) (by omega),
    Gap.add _ (j:=a+b) (by omega) (by omega)]
  omega

theorem Second.change (s : Size a c) (f : Second a c y r b P) (d : r=y) :
    One a c (y-1) b (duo a c P (a+(y-1)) (3*a+(y-2))) := by
  have := s.width; have := s.offset; have := s.even; have := s.odd; have ke : k a c = a+1-c := rfl
  have := f.low; have := f.le; have := f.top; have := f.even; have := f.evenR; have := f.stock.stop; have := f.limit; have := f.stock.odd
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

theorem Second.shorter (s : Size a c) (f : Second a c y r b P)
    (l : 2≤i) (u : i+1<r) (v : i+1<y-1) (e : i%2=0) :
    Second a c y i b (duo a c P (a+i) (a+i+1)) := by
  have := s.width; have := s.offset; have := s.even; have := s.odd; have ke : k a c = a+1-c := rfl
  have := f.low; have := f.le; have := f.top; have := f.even; have := f.evenR; have := f.stock.stop; have := f.limit; have := f.stock.odd
  have t := f.toPacket.drop (j:=a+i+1) s (by omega) (by omega) (by omega) (.inl rfl) (by omega)
  refine ⟨t.toFrame,l,by omega,f.top,f.even,e,t.high,t.prefixB,t.lowC,t.highC,t.evenC,t.roof,fun p => f.gap p.1.1,fun p => p.1.2 (.inl rfl),
    f.aligned.drop (i:=a+i) (by omega) (fun z l r => duoBefore (by omega) (by omega)) (by omega),
    ⟨(duoSame (by omega) (by omega) (by omega) (by omega)).mpr f.pre.1,
     (duoSame (by omega) (by omega) (by omega) (by omega)).mpr f.pre.2⟩,
    f.shifted.byEq (by omega) (fun z j w => duoSame (by omega) (by omega) (by omega) (by omega)),?_,
    (fun _ => by omega),f.limit,t.light⟩
  exact (f.strip.sub (Nat.le_refl _) (by omega) rfl).byEq (by omega) (fun z j v =>
    (f.toPacket.afterD s (by omega) (by omega) (by omega) (.inl rfl) j (by omega)).trans
      (and_iff_left (by omega)))

theorem Second.outer (s : Size a c) (f : Second a c y r b P)
    (l : 2*a+k a c≤z) (v : z<3*a+min r (y-2)) (p : P z) :
    Hall.Answer a c (Family a c) (cut a c P z) := by
  have := s.width; have := s.offset; have := s.even; have := s.odd; have ke : k a c = a+1-c := rfl
  have := f.low; have := f.le; have := f.top; have := f.even; have := f.evenR; have := f.stock.stop; have := f.limit; have := f.stock.odd
  apply packetOuter s f.toPacket (by omega) (by omega) (by omega) f.strip _ l v p
  intro i j l u v m g d
  refine .inr ⟨y,r,b,g.toFrame,f.low,f.le,f.top,f.even,f.evenR,g.high,g.prefixB,g.lowC,g.highC,g.evenC,g.roof,fun p => f.gap p.1.1,fun p => f.first p.1.1,
    f.aligned.byEq (by omega) (fun z j w => duoSame (by omega) (by omega) (by omega) (by omega)),
    ⟨(duoSame (by omega) (by omega) (by omega) (by omega)).mpr f.pre.1,
     (duoSame (by omega) (by omega) (by omega) (by omega)).mpr f.pre.2⟩,
    f.shifted.byEq (by omega) (fun z j w => duoSame (by omega) (by omega) (by omega) (by omega)),
    d,fun h => ⟨(duoSame (by omega) (by omega) (by omega) (by omega)).mpr (f.tail h).1,
      fun p => (f.tail h).2 p.1.1⟩,f.limit,g.light⟩

theorem Second.special (s : Size a c) (f : Second a c y r b P)
    (d : r=y) (v : z=a+(y-1) ∨ z=3*a+(y-2)) :
    Hall.Answer a c (Family a c) (cut a c P z) := by
  have := s.width; have := s.offset; have := s.even; have := s.odd; have ke : k a c = a+1-c := rfl
  have := f.low; have := f.le; have := f.top; have := f.even; have := f.evenR; have := f.stock.stop; have := f.limit; have := f.stock.odd
  rcases v with rfl|rfl
  · exact .inr ⟨_,⟨(f.tail d).1,by unfold D; omega⟩,.inl ⟨_,_,f.change s d⟩⟩
  refine .inr ⟨_,survives f.pre.2 (by omega) (by omega),.inl ⟨y-1,b,?_⟩⟩
  change One a c (y-1) b (duo a c P (3*a+(y-2)) (a+(y-1)))
  rw [swapped]; exact f.change s d

end
end NearPass.Hinge.Parcel
