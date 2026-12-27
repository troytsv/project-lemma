import NearLineMiddleAnchorGapApply
namespace NearPass.Anchor.Gap
open Interval NearRim Band Hall Pen
noncomputable section
variable {a c x y i j l r z p h b t w u v m e : Nat} {P Q : Board}
set_option maxHeartbeats 1000000

theorem oddPuncture (s : Size a c) (ll : LowLaw a c) (hl : HighLaw a c) (hh : HallLaw a c)
    (sl : ShortLaw a c) (pl : ProtectedLaw a c) (tl : TwoRowsLaw a c) (ol : OriginLaw a c) :
    Hinge.Parcel.OddPuncture a c := by
  intro P h e x f p u o
  have := f.odd;have := f.top;have := f.stock.stop
  have := s.width; have := s.offset; have := s.even; have := s.odd; have ke : k a c = a+1-c := rfl
  have g : River a c h e P := by
    refine ⟨f.toFrame,by omega,f.odd,f.top,f.stock,f.prefixB,f.shifted,
      fun i u=>(f.lowC _ (by omega)).mpr u,fun q=>Nat.lt_irrefl _ ((f.lowC _ (by omega)).mp q),
      ?_,fun z q=>by have := f.roof z q;omega⟩
    intro z b t n;obtain ⟨i,rfl⟩:=Nat.exists_eq_add_of_le (show 2*a≤z by omega)
    rw [Nat.add_assoc,f.lowC _ (by omega),f.lowC _ (by omega)];omega
  by_cases r : x=1
  · have z : ¬P (2*a+k a c+0) := fun j=>by have := (f.highC 0 (by omega) j).1;omega
    have d : ¬P (2*a+k a c+1) := fun j=>by have := (f.highC 1 (by omega) j).1;omega
    exact g.reply s ll hl hh sl pl tl ol p u o (v:=2) (.inr ⟨rfl,r,z,d⟩)
  exact g.reply s ll hl hh sl pl tl ol p u o (v:=0) (.inl ⟨rfl,by omega⟩)

#print axioms oddPuncture

end
end NearPass.Anchor.Gap
