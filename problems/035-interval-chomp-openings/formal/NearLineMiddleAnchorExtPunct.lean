import NearLineMiddleAnchorExtPair
namespace NearPass.Anchor.Spine
open Interval NearRim Band
noncomputable section
variable {a c x y i j l r z p h b t u v m e : Nat} {P Q : Board}
set_option maxHeartbeats 1000000


theorem punct (s : Size a c) (ll : LowLaw a c) (hl : HighLaw a c)
    (hh : HallLaw a c) (sl : ShortLaw a c) (pl : ProtectedLaw a c) (f : Pierce a c h l z P) :
    Loss a c off P := by
  have := s.width; have := s.offset; have := s.even; have := s.odd; have ke : k a c = a+1-c := rfl
  have := f.range; have := f.top; have := f.odd; have := f.lo; have := f.hi; have := f.key
  have b := f.front 0 (by omega)
  have b1 := f.front 1 (by omega)
  have b2 := f.front 2 (by omega)
  have q := (f.row (2*a) (by omega)).mpr ⟨by omega,by omega⟩
  obtain ⟨_,u,n⟩ := f.low s
  have last := f.last s
  have hs : H a c P (c-2)=1 := popSingle (by omega) (by omega) last (by intros; omega)
  by_cases small : l=1 ∧ h=3
  · have := f.h2 s small.1
    exact sl.two ⟨f.toFrame,b,b1,q,(f.row _ (by omega)).mpr ⟨by omega,by omega⟩,
      fun i t r => by have := (f.row _ r).mp t; omega⟩ n b2 last (by omega) (by omega)
      (by omega) hs u
  have long : l=1 → 3<h := by omega
  apply recursion.mpr
  refine ⟨id,?_⟩
  rintro ⟨i,p,d⟩
  by_cases early : i<a
  · exact LowC.lowQuiet s ll hl f.toFrame b (fun _ => f.pen s) u _ early ⟨p,d⟩
  by_cases late : 2*a≤i
  · have := f.count (i:=a) s (by omega)
    exact meetC s hh f.toFrame (fun y p => by have := f.bound s y p; omega) n
      (by omega) b q late p d
  by_cases first : i=a
  · subst i; exact LowC.pure0 s hh f.toFrame (f.bound s) n p d
  by_cases high : a+(c-2)≤i
  · by_cases end1 : i=2*a-1
    · subst i
      by_cases w : l=1
      · exact Hall.done (survives ((f.row (2*a+2) (by omega)).mpr ⟨by omega,by omega⟩)
          (by omega) (by omega)) (oddEnd s ll hl hh (f.lastOne s w)) d
      exact Hall.done (survives b (by omega) (by omega)) (f.lastMany s ll hl hh (by omega)) d
    by_cases end2 : i=2*a-2
    · subst i; exact f.penMove s ll hl hh sl long d
    exact f.highMove s pl high (by omega) p d
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (show a≤i by omega)
  by_cases e : j=1 ∨ l=1 ∧ j=2
  · have w : T a P j=1 := popSingle (by omega) (by omega) q (by
      intro y g v p; have := (f.row _ g).mp p; omega)
    exact LowC.hitLow s ll f.toFrame u (by omega) hs last (by omega) p b1 q (.inr (by omega)) d
  obtain ⟨t,k',v,p',ne,w⟩ : ∃ t, 2≤t ∧ t<c-2 ∧ P (a+t) ∧ t≠j ∧
      (1<l ∧ min (a+j) (a+t)=a+2 ∨ l=1 ∧ min (a+j) (a+t)=a+3) := by
    by_cases w : l=1
    · by_cases y : j=3
      · exact ⟨c-3,by omega,by omega,f.edge s,by omega,.inr ⟨w,by omega⟩⟩
      exact ⟨3,by omega,by omega,f.front _ (long w),by omega,.inr ⟨w,by omega⟩⟩
    by_cases y : j=2
    · exact ⟨c-3,by omega,by omega,f.edge s,by omega,.inl ⟨by omega,by omega⟩⟩
    exact ⟨2,by omega,by omega,b2,by omega,.inl ⟨by omega,by omega⟩⟩
  exact Hall.done (survives p' (by omega) (by omega)) (f.pair s ll hl hh sl
    (by omega) (by omega) (by omega) (by omega) p p' (by omega) w) d

#print axioms punct

end
end NearPass.Anchor.Spine
