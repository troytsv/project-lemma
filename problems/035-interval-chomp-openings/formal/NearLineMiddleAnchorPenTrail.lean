import NearLineMiddleAnchorPenSmallClose
namespace NearPass.Anchor.Pen
open Interval NearRim Band Hall Two
noncomputable section
variable {a c x y i j l r z p h b t w u v m e : Nat} {P Q : Board}
set_option maxHeartbeats 1000000

structure Trail (a c l t : Nat) (P : Board) extends Frame a c P where
  low : 2≤t
  high : t≤c-4
  even : t%2=0
  odd : l%2=1
  left : 0<l
  before : l<t
  row : ∀ z, a≤z → z<2*a → (P z ↔ z≤a+k a c+t)
  bound : ∀ z, P z → z<2*a+k a c+t+1
  origin : P (2*a)
  gap : ¬P (2*a+l)
  pre : pairs P (2*a+1) (2*a+l)
  post : pairs P (2*a+(l+1)) (2*a+t)

theorem Trail.get (s : Size a c) (f : Trail a c l t P) (d : a≤z) (w : z≤a+k a c+t) :
    P z := by
  have := s.width; have := s.offset; have := s.even; have := s.odd; have ke : k a c = a+1-c := rfl
  have := f.low; have := f.high; have := f.odd; have := f.even; have := f.left; have := f.before
  exact (f.row _ d (by omega)).mpr w

theorem Trail.roof (s : Size a c) (f : Trail a c l t P) (z : Nat) (r : P z) :
    z<3*a := by
  have := s.width; have := s.offset; have := s.even; have := s.odd; have ke : k a c = a+1-c := rfl
  have := f.low; have := f.high; have := f.odd; have := f.even; have := f.left; have := f.before
  have := f.bound z r; omega

theorem Trail.eb (s : Size a c) (f : Trail a c l t P) : above a P%2=1 := by
  have := s.width; have := s.offset; have := s.even; have := s.odd; have ke : k a c = a+1-c := rfl
  have := f.low; have := f.high; have := f.odd; have := f.even; have := f.left; have := f.before
  unfold above
  rw [Gap.add _ (j:=a+k a c+t+1) (by omega) (by omega),
    popfull (r:=a+k a c+t+1) (fun _ h v => f.get s h (by omega)),
    pop0 (l:=a+k a c+t+1) (fun z l u p => by have := (f.row _ (by omega) u).mp p; omega)]
  omega

theorem Trail.last (s : Size a c) (f : Trail a c l t P) : ¬P (2*a-1) := by
  have := s.width; have := s.offset; have := s.even; have := s.odd; have ke : k a c = a+1-c := rfl
  have := f.low; have := f.high; have := f.odd; have := f.even; have := f.left; have := f.before
  intro p; have := (f.row _ (by omega) (by omega)).mp p;omega

theorem Trail.mid (f : Trail a c l t P) : T a P (l+1)%2=1 := by
  have := f.left; have := f.odd
  have g := oddFrom f.origin (by omega) f.pre (by omega)
  unfold T; rw [← Nat.add_assoc,pop,ite_eq_left (show 2*a≤2*a+l by omega),bit0 f.gap]
  omega

theorem Trail.ec (f : Trail a c l t P) : T a P t%2=1 := by
  have := f.before; have := f.odd; have := f.even
  have b := f.mid; unfold T at *
  have := f.post.even (by omega)
  rw [Gap.add _ (j:=2*a+(l+1)) (by omega) (by omega)]
  omega

theorem Trail.split (f : Trail a c l t P) (d : 0<i) (v : i≤t) (e : T a P i%2=0) :
    i<t ∧ CutOK a l t P i ∧ (l+1<i → i%2=1) := by
  have := f.before; have := f.odd; have := f.even
  by_cases b : i≤l
  · obtain ⟨j,r,w⟩ := splitShift (x:=2*a+i) f.pre f.origin f.odd (by omega) (by omega) e
    have m := f.pre (2*a+i-1) (by omega) (by omega) (by omega)
    rw [show 2*a+i-1+1=2*a+i by omega] at m
    exact ⟨by omega,⟨by omega,by rwa [show 2*a+(i-1)=2*a+i-1 by omega],m.mp w,by omega,
      .inl ⟨by omega,by omega⟩⟩,fun _ => by omega⟩
  have q := f.mid; unfold T at q e
  rw [Gap.add _ (j:=2*a+(l+1)) (by omega) (by omega)] at e
  have n : i%2=1 := by
    by_cases g : i%2=1
    · exact g
    have := (f.post.sub (j:=2*a+i) (Nat.le_refl _) (by omega) rfl).even (by omega)
    omega
  have m := f.post (2*a+(i-1)) (by omega) (by omega) (by omega)
  rw [show 2*a+(i-1)+1=2*a+i by omega] at m
  have p : P (2*a+(i-1)) := by
    apply Classical.byContradiction; intro g
    have := (f.post.sub (j:=2*a+(i-1)) (Nat.le_refl _) (by omega) rfl).even (by omega)
    rw [show 2*a+i=2*a+(i-1)+1 by omega,pop,ite_eq_left (show 2*a+(l+1)≤2*a+(i-1) by omega),bit0 g] at e
    omega
  exact ⟨by omega,⟨by omega,p,m.mp p,by omega,.inr (by omega)⟩,fun _ => n⟩

end
end NearPass.Anchor.Pen
