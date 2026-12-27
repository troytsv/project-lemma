import NearLineMiddleAnchorPenSmallGap
namespace NearPass.Anchor.Pen
open Interval NearRim Band Hall Two
noncomputable section
variable {a c x y i j l r z p h b t w u v m e : Nat} {P Q : Board}
set_option maxHeartbeats 1000000

theorem small (s : Size a c) (ll : LowLaw a c) (hl : HighLaw a c)
    (hh : HallLaw a c) (sl : ShortLaw a c) (tl : TwoRowsLaw a c)
    (ol : OriginLaw a c) (f : Small a c l m y P) : Loss a c off P := by
  have := s.width; have := s.offset; have := s.even; have := s.odd; have ke : k a c = a+1-c := rfl
  have := f.lo; have := f.hi; have := f.odd; have := f.width; have := f.le; have := f.max; have := f.mode
  by_cases short : m=3
  · exact f.three s ll hl hh sl short
  have b0 := f.yes (i:=a) (by omega) (by omega) (by omega) (by omega) (by omega)
  have b1 := f.yes (i:=a+1) (by omega) (by omega) (by omega) (by omega) (by omega)
  have c0 := (f.row (2*a) (by omega)).mpr (by omega)
  have roof : ∀ z, P z → z<2*a+k a c := by
    intro z p; by_cases e : z<2*a
    · omega
    have n := (f.row _ (by omega)).mp p; omega
  apply recursion.mpr; refine ⟨id,?_⟩
  rintro ⟨i,p,v⟩
  by_cases l' : i<a
  · exact f.quiet s ll hl i l' ⟨p,v⟩
  by_cases u : 2*a≤i
  · exact meetC s hh f.toFrame roof (f.evenB s) (f.evenC s) b0 c0 u p v
  by_cases last : i=2*a-1
  · subst i
    by_cases d : k a c + (m-1)≤y
    · exact done (survives b0 (by omega) (by omega)) (f.endFew s ll hl hh d) v
    have q := (f.row (2*a+(m-1)) (by omega)).mpr (by omega)
    exact done (survives q (by omega) (by omega)) (ret s ll hl tl ol (f.endMany s (by omega))) v
  by_cases z : i=a
  · subst i
    have n : above a (cut a c P a)+1=above a P := dPop (by omega) (by omega) (by omega) p
    have := f.evenB s
    exact oddPure s ll hl (f.toFrame.keep (by omega)) (by omega)
      (fun z p => by have := roof z p.1; have := p.2; unfold D at this; omega) v
  by_cases g : i=a+1 ∨ l=1 ∧ i=a+2
  · obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le (show a≤i by omega)
    have h : T a P i=1 := popSingle (by omega) (by omega) c0 (by
      intro z j u p; have := (f.row _ j).mp p; omega)
    have j := f.yes (i:=a+(c-3)) (by omega) (by omega) (by omega) (by omega) (by omega)
    obtain ⟨x,t,l,h',e⟩ := swing s (f.last s) (by omega) (by omega) j
      (fun z l v q => by have := (f.cols _ (by omega) (by omega)).mp q;omega)
    exact LowC.hitLow s ll f.toFrame e (by omega) h' (f.last s) (by omega) p b1 c0 (.inr (by omega)) v
  by_cases y' : i=a+(c-3) ∧ c-2≤y
  · rw [y'.1] at p v; exact f.edgeLoss s ll hl hh y'.2 p v
  by_cases d : l=1
  · exact f.short s ll hl hh sl d (by omega) (by omega) (by omega) (by omega) p v
  exact f.long s ll hl hh (by omega) (by omega) (by omega) (by omega) p v


#print axioms small

end
end NearPass.Anchor.Pen
