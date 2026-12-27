import NearLineMiddleAnchorExtLast
namespace NearPass.Anchor.Spine
open Interval NearRim Band
noncomputable section
variable {a c x y i j l r z p h b t u v m e : Nat} {P Q : Board}
set_option maxHeartbeats 1000000


theorem Pierce.twin (s : Size a c) (f : Pierce a c h l z P)
    (i1 : a+2≤i) (i2 : i<2*a)
    (j1 : a+2≤j) (j2 : j<2*a)
    (d : 1<l ∧ m=1 ∧ min i j=a+2 ∨ l=1 ∧ m=2 ∧ min i j=a+3) :
    Twin a c m (duo a c P i j) := by
  have := s.width; have := s.offset; have := s.even; have := s.odd; have ke : k a c = a+1-c := rfl
  have := f.range; have := f.top; have := f.odd; have := f.lo; have := f.hi; have := f.key
  refine ⟨duoFrame f.toFrame (by omega) (by omega),
    (duoSame (by omega) (by omega) (by omega) (by omega)).mpr (f.front 0 (by omega)),
    (duoSame (by omega) (by omega) (by omega) (by omega)).mpr (f.front 1 (by omega)),
    (duoSame (by omega) (by omega) (by omega) (by omega)).mpr
      ((f.row _ (by omega)).mpr ⟨by omega,by omega⟩),
    (duoSame (by omega) (by omega) (by omega) (by omega)).mpr
      ((f.row _ (by omega)).mpr ⟨by omega,by omega⟩),?_⟩
  intro t p v
  rw [duoEq,f.row t v] at p; unfold D at p; omega

theorem Pierce.pair (s : Size a c) (ll : LowLaw a c) (hl : HighLaw a c)
    (hh : HallLaw a c) (sl : ShortLaw a c) (f : Pierce a c h l z P)
    (i1 : a+2≤i) (i2 : i<a+(c-2)) (j1 : a+2≤j) (j2 : j<a+(c-2))
    (p : P i) (q : P j) (e : i≠j)
    (w : 1<l ∧ min i j=a+2 ∨ l=1 ∧ min i j=a+3) :
    Loss a c off (duo a c P i j) := by
  have := s.width; have := s.offset; have := s.even; have := s.odd; have ke : k a c = a+1-c := rfl
  have := f.range; have := f.top; have := f.odd; have := f.lo; have := f.hi; have := f.key
  have v := f.low s
  have n : above a (duo a c P i j)+2=above a P :=
    duoCount p q e (by omega) (by omega) (by omega) (by omega) (by omega) c
  have m : U a (duo a c P i j) (c-2)+2=U a P (c-2) :=
    duoCount p q e (by omega) i2 (by omega) j2 (by omega) c
  have b : duo a c P i j (2*a-1) :=
    (duoSame (by omega) (by omega) (by omega) (by omega)).mpr (f.last s)
  have eq : H a c (duo a c P i j) 2=H a c P 2 :=
    popEq (fun y l r => duoSame (by omega) (by omega) (by omega) (by omega))
  have high : H a c (duo a c P i j) (c-2)=1 :=
    popSingle (by omega) (by omega) b (by intros;omega)
  rcases w with ⟨r,t⟩|⟨r,t⟩
  · have g := f.twin s i1 (by omega) j1 (by omega) (.inl ⟨r,rfl,t⟩)
    have d := f.suffix (i:=2) s r (by omega)
    apply anchor s ll hl hh (x:=2) (r:=2) (t:=c-2)
    refine ⟨⟨g.1,by omega,by omega,by omega,by omega,by omega,by omega,
      fun p => by have := (duoBefore (by omega) (by omega)).mp p; omega,?_,?_⟩,
      by omega,by omega,by omega,b,by omega,high,by omega⟩
    · intro y l u o; rw [show y=a by omega]; exact iff_of_true g.2.1 g.2.2.1
    intro y l; constructor
    · intro d; have := g.2.2.2.2.2 _ d l; omega
    intro w; have v : y=2*a ∨ y=2*a+1 := by omega
    rcases v with rfl|rfl
    · exact g.2.2.2.1
    exact g.2.2.2.2.1
  have g := f.twin s i1 (by omega) j1 (by omega) (.inr ⟨r,rfl,t⟩)
  have d := f.h2 s r
  exact sl.two g (by omega)
    ((duoSame (by omega) (by omega) (by omega) (by omega)).mpr (f.front 2 (by omega)))
    b (by omega) (by omega) (by omega) high (by omega)

theorem Pierce.penMove (s : Size a c) (ll : LowLaw a c) (hl : HighLaw a c)
    (hh : HallLaw a c) (sl : ShortLaw a c) (f : Pierce a c h l z P)
    (long : l=1 → 3<h) : won a c (cut a c P (2*a-2)) := by
  have := s.width; have := s.offset; have := s.even; have := s.odd; have ke : k a c = a+1-c := rfl
  have := f.range; have := f.top; have := f.odd; have := f.lo; have := f.hi; have := f.key
  obtain ⟨i,v,d⟩ : ∃ i, i<h ∧ (1<l ∧ i=2 ∨ l=1 ∧ i=3) := by
    by_cases b : l=1
    · exact ⟨_,long b,.inr ⟨b,rfl⟩⟩
    exact ⟨2,by omega,.inl ⟨by omega,rfl⟩⟩
  have q := f.front i v
  have p := f.pen s
  have v := f.low s
  have n : above a (duo a c P (2*a-2) (a+i))+2=above a P :=
    duoCount p q (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) c
  have b : duo a c P (2*a-2) (a+i) (2*a-1) :=
    (duoSame (by omega) (by omega) (by omega) (by omega)).mpr (f.last s)
  have t : duo a c P (2*a-2) (a+i) (a+(c-3)) :=
    (duoSame (by omega) (by omega) (by omega) (by omega)).mpr (f.edge s)
  have high : H a c (duo a c P (2*a-2) (a+i)) (c-3)=1 :=
    popSingle (by omega) (by omega) b (fun y j k' w => by have := w.1.2; unfold D at this; omega)
  apply Hall.done (survives q (by omega) (by omega))
  change Loss a c off (duo a c P (2*a-2) (a+i))
  rcases d with ⟨r,rfl⟩|⟨r,rfl⟩
  · have g := f.twin s (i:=2*a-2) (j:=a+2) (by omega) (by omega) (by omega) (by omega)
      (.inl ⟨r,rfl,by omega⟩)
    have e : H a c (duo a c P (2*a-2) (a+2)) 1+1=H a c P 1 :=
      popDrop (by omega) (by omega) p (fun y j v => by
        rw [duoBefore (by omega) (by omega)]; exact and_congr_right (fun _ => by omega))
    have := f.suffix (i:=1) s r (by omega)
    exact sl.one g (by omega) (fun p => p.2 (.inl rfl)) t b high (by omega)
      ((f.shifted.sub (by omega) (by omega) (by omega)).byEq (by omega)
        (fun y j v => duoSame (by omega) (by omega) (by omega) (by omega)))
  have g := f.twin s (i:=2*a-2) (j:=a+3) (by omega) (by omega) (by omega) (by omega)
    (.inr ⟨r,rfl,by omega⟩)
  have e : H a c (duo a c P (2*a-2) (a+3)) 2+1=H a c P 2 :=
    popDrop (by omega) (by omega) p (fun y j v => by
      rw [duoBefore (by omega) (by omega)]; exact and_congr_right (fun _ => by omega))
  have m : U a (duo a c P (2*a-2) (a+3)) (c-3)+1=U a P (c-3) :=
    popDrop (by omega) (by omega) q (fun y j v => by
      rw [duoBefore (by omega) (by omega)]; exact and_congr_right (fun _ => by omega))
  have := f.h2 s r
  exact NearPass.Anchor.pen s ll hl hh sl ⟨g,by omega,
    (duoSame (by omega) (by omega) (by omega) (by omega)).mpr (f.front 2 (by omega)),
    t,b,by omega,high,by omega,(duoSame (by omega) (by omega) (by omega) (by omega)).mpr
      ((f.high s _ (by omega) (by omega)).mpr (by omega)),by omega⟩

end
end NearPass.Anchor.Spine
