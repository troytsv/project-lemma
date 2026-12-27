import NearLineMiddleAnchorGapBase
namespace NearPass.Anchor.Gap
open Interval NearRim Band Hall Pen
noncomputable section
variable {a c x y i j l r z p h b t w u v m e : Nat} {P Q : Board}
set_option maxHeartbeats 1000000

structure River (a c h e : Nat) (P : Board) extends Frame a c P where
  low : 3≤h
  odd : h%2=1
  top : h≤e
  stock : Hinge.Parcel.Stock a c e P
  left : ∀ i,i<h → P (a+i)
  shifted : pairs P (a+h) (a+e)
  cols : ∀ i,i<h → P (2*a+i)
  gap : ¬P (2*a+h)
  cp : pairs P (2*a+(h+1)) (2*a+k a c)
  roof : ∀ z,P z → z<3*a+(c-2)

theorem River.pairsB (s : Size a c) (f : River a c h e P) :
    pairs P (a+1) (a+e) := by
  have := s.width; have := s.offset; have := s.even; have := s.odd; have ke : k a c = a+1-c := rfl
  have := f.low;have := f.top;have := f.odd
  intro i b u t
  by_cases j : a+h≤i
  · exact f.shifted _ j u (by omega)
  obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le (show a≤i by omega)
  rw [Nat.add_assoc];exact iff_of_true (f.left _ (by omega)) (f.left _ (by omega))

theorem River.bp (s : Size a c) (f : River a c h e P) : U a P (c-2)%2=0 := by
  have := s.width; have := s.offset; have := s.even; have := s.odd; have ke : k a c = a+1-c := rfl
  have := f.low;have := f.top;have := f.odd;have := f.stock.stop;have := f.stock.odd
  have z := oddFrom (show P a from f.left 0 (by omega)) (by omega) (f.pairsB s) (by omega)
  have y := f.stock.aligned.even (by omega)
  unfold U;rw [Gap.add _ (j:=a+(e+1)) (by omega) (by omega),
    ← Nat.add_assoc,pop,ite_eq_left (show a≤a+e by omega),bit1 f.stock.edge]
  rw [← Nat.add_assoc] at y; omega

theorem River.eb (s : Size a c) (f : River a c h e P) : above a P%2=1 := by
  have := s.width; have := s.offset; have := s.even; have := s.odd; have ke : k a c = a+1-c := rfl
  have := f.stock.center
  have t := f.bp s;unfold U at t
  unfold above;rw [Gap.add _ (j:=a+(c-2)) (by omega) (by omega),
    Gap.add _ (l:=a+(c-2)) (j:=a+2*(c-1)) (by omega) (by omega),popfull f.stock.high];omega

theorem River.cc (s : Size a c) (f : River a c h e P) : T a P (c-2)%2=1 := by
  have := s.width; have := s.offset; have := s.even; have := s.odd; have ke : k a c = a+1-c := rfl
  have := f.low;have := f.top;have := f.odd;have := f.stock.stop
  have y := (f.cp.sub (j:=2*a+(c-2)) (Nat.le_refl _) (by omega) rfl).even (by omega)
  unfold T;rw [Gap.add _ (j:=2*a+(h+1)) (by omega) (by omega),
    ← Nat.add_assoc,pop,ite_eq_left (show 2*a≤2*a+h by omega),bit0 f.gap,
    popfull (r:=2*a+h) (by
      intro z l v;obtain ⟨i,rfl⟩:=Nat.exists_eq_add_of_le l;exact f.cols _ (by omega))]
  rw [← Nat.add_assoc] at y;omega

end
end NearPass.Anchor.Gap
