import NearLineMiddlePassSpec
namespace NearPass.High
open Interval NearRim
noncomputable section
variable {a c i j x y z b r t : Nat} {P : Board}

structure Win (a c r : Nat) (P : Board) : Prop extends Frame a c P where
  lt : r<c-1
  win : goodAt a c off P (k a c+r)

theorem Win.stop (u : Win a c r P) {x : Nat} :
    ¬goodAt a c off (cut a c P (k a c+r)) x := fun q => (recursion.mp u.win.2).2 ⟨_,q⟩

theorem gate (s : Size a c) (u : Win a c r P) (l : c-1≤t) (h : t<d a c) :
    U a P t%2=1 := by
  have := s.width; have := s.offset; have e := u.lt
  unfold d at h
  by_cases v : U a P t%2=0
  · apply False.elim
    apply u.stop (x:=t)
    refine twoA s u.field u.base u.win.1 (by unfold k; omega)
      (u.base _ (by omega) (.inl h)) (by omega) (by unfold k; omega)
      (b:=0) (by omega) (.inl (by omega)) ?_ ?_
    · intro z i f g; unfold D k at *; omega
    have p : above a (duo a c P (k a c+r) t)=U a P t := by
      unfold above U
      rw [Gap.add _ (j:=a+t) (by omega) (by omega), pop0 (l:=a+t) (by
        intro z i j p; have f := p.1.2; have g := p.2; unfold D at f g; unfold k at f; omega),Nat.add_zero]
      apply popEq
      intro z i j
      exact ⟨fun p => p.1.1,fun p => ⟨⟨p,by unfold D k; omega⟩,by unfold D; omega⟩⟩
    rw [p]; exact v
  omega

theorem missing (s : Size a c) (u : Win a c r P) (l : c-1≤t) (h : t<d a c-1) :
    ¬P (a+t) := by
  intro p
  have f := gate s u l (by omega)
  have g := gate (t:=t+1) s u (by omega) (by omega)
  unfold U at f g
  rw [←Nat.add_assoc,pop,ite_eq_left (show a≤a+t by omega),bit1 p] at g
  omega

theorem noC (s : Size a c) (u : Win a c r P) (p : cut a c P (k a c+r) z) : z<2*a := by
  have := s.width; have := s.offset; have := u.lt
  have g := p.2; unfold D k at g
  by_cases l : z<2*a
  · exact l
  by_cases f : z<3*a
  · exact False.elim (missing (t:=c-1) s u (by omega) (by unfold d; omega)
      (u.field.2.2 z p.1 _ (.inr (by omega)) (by unfold D; omega)))
  exfalso; omega

theorem window (s : Size a c) (u : Win a c r P) (_v : x≤c-1)
    (p : duo a c P (k a c+r) x z) :
    z<a+x ∨ (a+k a c+x≤z ∧ z<a+k a c+r) := by
  have := s.width; have := s.offset; have := u.lt
  have e := noC s u p.1
  have f := p.1.2; have g := p.2
  unfold D k at *
  omega

theorem evenGround (s : Size a c) (u : Win a c r P) (h : x<a)
    (p : cut a c P (k a c+r) x) : ground a (duo a c P (k a c+r) x)%2=0 := by
  have := s.width; have := s.offset; have := s.even; have := s.odd; have := u.lt
  have := countA s u.field u.base
  have := ground_one (by unfold k; omega : k a c+r<a) u.win.1 c
  have := ground_one h p c
  unfold duo; omega

theorem lowA (s : Size a c) (u : Win a c r P) (v : x≤c-1) :
    cut a c P (k a c+r) x := by
  have := s.width; have := s.offset; have := u.lt
  exact survives (u.base _ (by omega) (.inl (by omega))) (by unfold k; omega) (by omega)

theorem compareU (s : Size a c) (u : Win a c r P) (v : x≤c-1) :
    U a (duo a c P (k a c+r) x) x=U a P x := by
  have := s.width; have := s.offset; have := u.lt
  apply popEq; intro z i j
  exact ⟨fun p => p.1.1,fun p => ⟨⟨p,by unfold D k; omega⟩,by unfold D; omega⟩⟩

theorem compareH (s : Size a c) (u : Win a c r P) (_v : x≤c-1) :
    H a c (duo a c P (k a c+r) x) x=pop P (a+k a c+x) (a+k a c+r) := by
  have := s.width; have := s.offset; have := u.lt
  by_cases p : x≤r
  · unfold H
    rw [Gap.add _ (j:=a+k a c+r) (by omega) (by unfold k; omega),
      pop0 (l:=a+k a c+r) (by intro z i j t; exact t.1.2 (by unfold D k at *; omega)),Nat.add_zero]
    apply popEq; intro z i j
    exact ⟨fun p => p.1.1,fun p => ⟨⟨p,by unfold D k at *; omega⟩,by unfold D k at *; omega⟩⟩
  unfold H
  rw [pop0 (by intro z i j t; exact t.1.2 (by unfold D k at *; omega)),pop0 (by intro z i j; omega)]

#print axioms missing
end
end NearPass.High
