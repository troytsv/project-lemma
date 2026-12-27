import NearLineMiddleAnchorGapBranch
namespace NearPass.Anchor.Gap
open Interval NearRim Band Hall Pen
noncomputable section
variable {a c x y i j l r z p h b t w u v m e : Nat} {P Q : Board}
set_option maxHeartbeats 1000000

theorem Branch.arcing (s : Size a c) (ll : LowLaw a c) (hl : HighLaw a c)
    (tl : TwoRowsLaw a c) (ol : OriginLaw a c)
    (f : Branch a c h P) (d : Dart a c w P) (low : 1<w) (up : w≤c-2)
    (l : U a P w%2=0) (r : H a c P w%2=0) :
    won a c (cut a c P (2*a-1)) := by
  have := s.width; have := s.offset; have := s.even; have := s.odd; have ke : k a c = a+1-c := rfl
  have := f.low;have := f.high;have := f.eb;have := f.ec
  obtain ⟨j,u,b,p,g⟩:=d
  let Q := duo a c P (2*a-1) (2*a+j)
  have orig : Q (2*a) := (duoSame (by omega) (by omega) (by omega) (by omega)).mpr f.c0
  have copy : ∀ z,Q z → z<2*a+h := fun z p=>f.roof _ p.1.1
  obtain ⟨d0,m⟩ := g Q (fun z l v=> (duoBefore (by omega) (by omega)).trans
    (and_congr_right (fun _=>and_iff_right (by omega))))
  apply done (survives p (by omega) (by omega))
  apply ret s ll hl tl ol (b:=1) (w:=w)
  refine ⟨duoFrame f.toFrame (by omega) (by omega),fun z p=>by have := copy z p;omega,rfl,low,up,
    ?_,fun p=>p.1.2 (.inl rfl),(duoSame (by omega) (by omega) (by omega) (by omega)).mpr (f.b0 s),
    orig,(duoSame (by omega) (by omega) (by omega) (by omega)).mpr (f.b1 s),
    by intro z l v;omega,?_,?_,?_,?_,?_⟩
  · unfold above;rw [cPop (by omega) (.inr (by omega))]
    have g : above a (cut a c P (2*a-1))+1=above a P := dPop (by omega) (by omega) (by omega) f.last
    unfold above at *;omega
  · unfold U;rw [cPop (by omega) (.inr (by omega)),cPop (by omega) (.inr (by omega))];exact l
  · unfold H;rw [cPop (by omega) (.inr (by omega))]
    have g : H a c (cut a c P (2*a-1)) w+1=H a c P w :=
      dPop (by omega) (by omega) (by omega) f.last
    unfold H at *;omega
  · intro i l v e
    change T a Q i%2=0 at e;unfold T at e;rw [firstBit orig (by omega)] at e
    obtain ⟨h,t,y,z⟩ := d0 (2*a+i) (by omega) (by omega) (by omega)
    rw [show 2*a+i-1=2*a+(i-1) by omega] at y
    have j : i≠2 := fun e=>f.c1 (by rw [e] at y;exact y.1.1)
    have n : i≠w := by
      rintro rfl;rcases m with s'|s'|s'
      · omega
      · exact s' z
      exact s' y
    exact ⟨by omega,by omega,y,z,n,.inr (by omega)⟩
  · unfold F;rw [pop0 (fun z l _ p=>by have := copy z p;omega)]
  intro _ _ _ j r;have := copy _ r.2;omega

theorem Branch.arcTwo (s : Size a c) (ll : LowLaw a c) (hl : HighLaw a c)
    (tl : TwoRowsLaw a c) (ol : OriginLaw a c)
    (f : Branch a c h P) (d : Dart a c 2 P) (e : H a c P 2%2=0) :
    won a c (cut a c P (2*a-1)) := by
  have := s.width; have := s.offset; have := s.even; have := s.odd; have ke : k a c = a+1-c := rfl
  have := f.low;have := f.high;have := f.eb;have := f.ec
  apply f.arcing s ll hl tl ol d (by omega) (by omega) _ e
  unfold U; rw [popfull (by
    intro z l v;obtain ⟨i,rfl⟩:=Nat.exists_eq_add_of_le l;exact (f.edge _ (by omega)).mpr (by omega))]
  omega

end
end NearPass.Anchor.Gap
