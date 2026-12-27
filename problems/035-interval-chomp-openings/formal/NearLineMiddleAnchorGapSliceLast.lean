import NearLineMiddleAnchorGapSlice
namespace NearPass.Anchor.Gap
open Interval NearRim Band Hall Pen Two
noncomputable section
variable {a c x y i j l r z p h b t w u v m e : Nat} {P Q : Board}
set_option maxHeartbeats 1000000
theorem Slice.endFew (s : Size a c) (ll : LowLaw a c) (hl : HighLaw a c)
    (hh : HallLaw a c) (f : Slice a c h y P) (g : Branch a c h P)
    (d : y=k a c+h ∨ y=k a c+h-1 ∧ h%2=1) :
    Loss a c off (duo a c P (2*a-1) a) := by
  have := s.width; have := s.offset; have := s.even; have := s.odd; have ke : k a c = a+1-c := rfl
  have := f.lo;have := f.top;have := f.mid;have := f.limit
  have p := g.b0 s
  have n : above a (duo a c P (2*a-1) a)+2=above a P :=
    duoCount (g.last) p (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) c
  have := f.eb
  have g := duoFrame (x:=2*a-1) (y:=a) f.toFrame (by omega) (by omega)
  refine (hh.pure g ?_).mpr ⟨by omega,Hall.classify s ll hl g ?_ ?_⟩
  · intro i q; by_cases j : i<2*a
    · exact j
    have e := f.bound _ q.1.1; have := q.2; unfold D at this; omega
  · rintro i j ⟨u,r,⟨_,b0,b',_,o⟩|⟨v,_⟩⟩
    · have e : U a (duo a c P (2*a-1) a) i+1=U a P i :=
        popDrop (by omega) (by omega) p (fun z l r => by
          rw [duoBefore (by omega) (by omega)]; exact and_congr_right (fun _ => by omega))
      have pc : U a P i+(if h<i then 1 else 0)=i := by
        unfold U;split
        · have n : pop P a (a+i)+1=a+i-a := Spine.missingCount (i:=a+h)
            (by omega) (by omega) (by intro z l v;rw [f.cols _ l (by omega)];omega)
          omega
        rw [popfull (fun z l v=>(f.cols _ l (by omega)).mpr (by omega))];omega
      unfold H at r
      by_cases t : a+k a c+i<2*a-2
      · rw [Gap.add _ (j:=2*a-2) (by omega) (by omega),pop0 (l:=2*a-2) (by
            intro z b u p; have := (f.cols _ (by omega) u).mp p.1.1
            have := p.1.2; unfold D at this; omega)] at r
        by_cases n : k a c+i≤y
        · have v : pop (duo a c P (2*a-1) a) (a+k a c+i) (2*a-2)+1=2*a-2-(a+k a c+i) :=
            Spine.missingCount (i:=a+y) (by omega) (by omega) (by
              intro z j u;rw [duoSame (by omega) (by omega) (by omega) (by omega),
                f.cols _ (by omega) (by omega)]; omega)
          split at pc <;> omega
        rw [popfull (P:=duo a c P (2*a-1) a) (l:=a+k a c+i) (r:=2*a-2) (by
          intro z j u
          exact (duoSame (by omega) (by omega) (by omega) (by omega)).mpr ((f.cols _ (by omega) (by omega)).mpr (by omega)))] at r
        split at pc <;> omega
      rw [pop0 (P:=duo a c P (2*a-1) a) (l:=a+k a c+i) (r:=2*a) (by intro z b u p; have := (f.cols _ (by omega) u).mp p.1.1; have := p.1.2; unfold D at this; omega)] at r
      omega
    exact v.2 (by unfold D; omega)
  intro i j o
  exact o.blocksK ((duoSame (by omega) (by omega) (by omega) (by omega)).mpr
    ((f.cols _ (by omega) (by omega)).mpr (by omega)))

theorem sliceWin (s : Size a c) (ll : LowLaw a c) (hl : HighLaw a c)
    (hh : HallLaw a c) (sl : ShortLaw a c) (tl : TwoRowsLaw a c) (ol : OriginLaw a c)
    (f : Slice a c h y P) (e : y=c-2 ∨ y=k a c+h ∨ y=k a c+h-1) : Loss a c off P := by
  have := s.width; have := s.offset; have := s.even; have := s.odd; have ke : k a c = a+1-c := rfl
  have := f.lo;have := f.top;have := f.mid;have := f.limit
  obtain ⟨g,n⟩:= f.branch s (by omega)
  by_cases m : y=c-2
  · exact branchTwo s ll hl hh sl tl ol g (f.dart s (.inl rfl)) (by split at n <;> omega)
  apply branch s ll hl hh sl tl ol g (by intro _;omega)
  intro _
  by_cases v : y=k a c+h ∨ y=k a c+h-1 ∧ h%2=1
  · exact done (survives (g.b0 s) (by omega) (by omega)) (f.endFew s ll hl hh g v)
  apply g.arcing s ll hl tl ol (f.dart s (.inr rfl)) (by omega) (by omega)
  · unfold U;rw [popfull (fun z l v=>(f.cols _ l (by omega)).mpr (by omega))];omega
  have cnt : H a c P h+1=2*a-(a+k a c+h) := Spine.missingCount (i:=2*a-2)
    (by omega) (by omega) (by intro z l v;rw [f.cols _ (by omega) v];omega)
  omega

end
end NearPass.Anchor.Gap
