import NearLineMiddleAnchorGapRibbon
namespace NearPass.Anchor.Gap
open Interval NearRim Band Hall Pen
noncomputable section
variable {a c x y i j l r z p h b t w u v m e : Nat} {P Q : Board}
set_option maxHeartbeats 1000000

structure Branch (a c h : Nat) (P : Board) extends Frame a c P where
  low : 3≤h
  high : h≤c-4
  edge : ∀ i,i<c-2 → (P (a+i) ↔ i≠h)
  eb : above a P%2=0
  c0 : P (2*a)
  c1 : ¬P (2*a+1)
  c2 : P (2*a+2)
  ec : T a P a%2=0
  roof : ∀ z, P z → z<2*a+h
  last : P (2*a-1)
  pen : ¬P (2*a-2)
  prev : P (2*a-3)
  spare : P (a+k a c+1)
  many : h<c-4 → 4≤H a c P 2
  regular : h=c-4 → H a c P 2%2=0
  extra : H a c P 2%2=1 → P (a+k a c)

theorem Branch.b0 (s : Size a c) (f : Branch a c h P) : P a := by
  have := s.width; have := s.offset; have := s.even; have := s.odd; have ke : k a c = a+1-c := rfl
  have := f.low;have := f.high;have := f.eb;have := f.ec
  exact (f.edge 0 (by omega)).mpr (by omega)

theorem Branch.b1 (s : Size a c) (f : Branch a c h P) : P (a+1) := by
  have := s.width; have := s.offset; have := s.even; have := s.odd; have ke : k a c = a+1-c := rfl
  have := f.low;have := f.high;have := f.eb;have := f.ec
  exact (f.edge 1 (by omega)).mpr (by omega)

theorem Branch.b2 (s : Size a c) (f : Branch a c h P) : P (a+2) := by
  have := s.width; have := s.offset; have := s.even; have := s.odd; have ke : k a c = a+1-c := rfl
  have := f.low;have := f.high;have := f.eb;have := f.ec
  exact (f.edge 2 (by omega)).mpr (by omega)

theorem Branch.shortB (s : Size a c) (f : Branch a c h P) : U a P (c-3)%2=0 := by
  have := s.width; have := s.offset; have := s.even; have := s.odd; have ke : k a c = a+1-c := rfl
  have := f.low;have := f.high;have := f.eb;have := f.ec
  have n : pop P a (a+(c-3))+1=a+(c-3)-a :=
    Spine.missingCount (i:=a+h) (by omega) (by omega) (by
      intro z b u; obtain ⟨i,rfl⟩:= Nat.exists_eq_add_of_le b
      rw [f.edge _ (by omega)];omega)
  unfold U;omega

theorem Branch.endH (s : Size a c) (f : Branch a c h P) : H a c P (c-3)=1 := by
  have := s.width; have := s.offset; have := s.even; have := s.odd; have ke : k a c = a+1-c := rfl
  exact Pen.singleton s (by omega) f.last (fun z l r p=>f.pen (by rwa [show 2*a-2=z by omega]))

theorem Branch.quiet (s : Size a c) (ll : LowLaw a c) (hl : HighLaw a c)
    (f : Branch a c h P) : AFree a c P := by
  have := s.width; have := s.offset; have := s.even; have := s.odd; have ke : k a c = a+1-c := rfl
  have := f.low;have := f.high;have := f.eb;have := f.ec
  apply LowC.aQuiet s ll hl f.toFrame (f.b0 s)
  intro x u n b
  have g : c-3≤x := by
    by_cases d : x<c-3
    · have := LowC.oneAt f.last (l:=a+k a c+x) (r:=2*a) (by omega) (by omega)
        (by omega) (by omega) n f.prev
      omega
    omega
  right
  have e := f.ec
  unfold T at e
  rw [Gap.add _ (j:=2*a+x) (by omega) (by omega),pop0 (l:=2*a+x)
    (by intro z j _ p; have := f.roof _ p; omega)] at e
  unfold T; omega

theorem Branch.three (s : Size a c) (ll : LowLaw a c) (hl : HighLaw a c)
    (hh : HallLaw a c) (sl : ShortLaw a c)
    (f : Branch a c h P) (d : h≤4) : Loss a c off P := by
  have := s.width; have := s.offset; have := s.even; have := s.odd; have ke : k a c = a+1-c := rfl
  have := f.low;have := f.high;have := f.eb;have := f.ec
  have t : Twin a c 2 P := by
    refine ⟨f.toFrame,f.b0 s,f.b1 s,f.c0,f.c2,?_⟩
    intro z q b
    have := f.roof _ q
    have no : z≠2*a+1 := fun e=>f.c1 (e ▸ q)
    by_cases j : z=2*a+3
    · have n := f.ec;unfold T at n
      rw [Gap.add _ (j:=2*a+4) (by omega) (by omega),
        pop0 (l:=2*a+4) (fun z l v p=>by have := f.roof _ p;omega)] at n
      have r : pop P (2*a) (2*a+4)+1=2*a+4-2*a :=
        Spine.missingCount (i:=2*a+1) (by omega) (by omega) (by
          intro y l v;by_cases t : y=2*a+1
          · exact iff_of_false (t ▸ f.c1) (by omega)
          exact iff_of_true (by
            rcases (show y=2*a ∨ y=2*a+2 ∨ y=z by omega) with rfl|rfl|rfl
            · exact f.c0
            · exact f.c2
            exact q) t)
      omega
    omega
  by_cases e : H a c P 2%2=0
  · exact sl.two t f.eb (f.b2 s) f.last e (by omega) (by omega) (f.endH s) (f.shortB s)
  exact Anchor.pen s ll hl hh sl ⟨t,f.eb,f.b2 s,(f.edge _ (by omega)).mpr (by omega),f.last,
    f.shortB s,f.endH s,by omega,f.spare,by omega⟩

end
end NearPass.Anchor.Gap
