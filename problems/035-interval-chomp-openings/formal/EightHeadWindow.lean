import EightHeadLow

namespace EightHeadCore
open Interval
open Rim hiding ground
open MiddlePass
noncomputable section
variable {a c x y i j b v r t z : Nat} {P : Board}
set_option maxHeartbeats 1000000
open MiddlePass.High

-- MiddleHighAWindow with the lower offset bound relaxed to eight.
theorem gate (s : Range a c) (u : Win a c r P) (l : c-1≤t) (h : t<d a c) :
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

theorem missing (s : Range a c) (u : Win a c r P) (l : c-1≤t) (h : t<d a c-1) :
    ¬P (a+t) := by
  intro p
  have f := gate s u l (by omega)
  have g := gate (t:=t+1) s u (by omega) (by omega)
  unfold U at f g
  rw [←Nat.add_assoc,pop,ite_eq_left (show a≤a+t by omega),bit1 p] at g
  omega

theorem noC (s : Range a c) (u : Win a c r P) (p : cut a c P (k a c+r) z) : z<2*a := by
  have := s.width; have := s.offset; have := u.lt
  have g := p.2; unfold D k at g
  by_cases l : z<2*a
  · exact l
  by_cases f : z<3*a
  · exact False.elim (missing (t:=c-1) s u (by omega) (by unfold d; omega)
      (u.field.2.2 z p.1 _ (.inr (by omega)) (by unfold D; omega)))
  exfalso; omega

theorem window (s : Range a c) (u : Win a c r P) (_v : x≤c-1)
    (p : duo a c P (k a c+r) x z) :
    z<a+x ∨ (a+k a c+x≤z ∧ z<a+k a c+r) := by
  have := s.width; have := s.offset; have := u.lt
  have e := noC s u p.1
  have f := p.1.2; have g := p.2
  unfold D k at *
  omega

theorem evenGround (s : Range a c) (u : Win a c r P) (h : x<a)
    (p : cut a c P (k a c+r) x) : ground a (duo a c P (k a c+r) x)%2=0 := by
  have := s.width; have := s.offset; have := s.even; have := s.odd; have := u.lt
  have := countA s u.field u.base
  have := ground_one (by unfold k; omega : k a c+r<a) u.win.1 c
  have := ground_one h p c
  unfold duo; omega

theorem lowA (s : Range a c) (u : Win a c r P) (v : x≤c-1) :
    cut a c P (k a c+r) x := by
  have := s.width; have := s.offset; have := u.lt
  exact survives (u.base _ (by omega) (.inl (by omega))) (by unfold k; omega) (by omega)

theorem compareU (s : Range a c) (u : Win a c r P) (v : x≤c-1) :
    U a (duo a c P (k a c+r) x) x=U a P x := by
  have := s.width; have := s.offset; have := u.lt
  apply popEq; intro z i j
  exact ⟨fun p => p.1.1,fun p => ⟨⟨p,by unfold D k; omega⟩,by unfold D; omega⟩⟩

theorem compareH (s : Range a c) (u : Win a c r P) (_v : x≤c-1) :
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


-- MiddleHighATests with the lower offset bound relaxed to eight.
theorem reject (s : Range a c) (u : Win a c r P) (f : FanLaw a c) (v : x≤c-2)
    (w : (U a P x%2=0 ∧ pop P (a+k a c+x) (a+k a c+r)%2=0) ∨
       (U a P x%2=1 ∧ pop P (a+k a c+x) (a+k a c+r)%2=1 ∧
        ∃ b, b<x ∧ MinB a P b ∧ b%2=0)) : False := by
  have := s.width; have := s.offset; have := u.lt
  have g := lowA s u (x:=x) (by omega)
  apply u.stop (x:=x)
  refine ⟨g,(f x _ ⟨(u.field.cutAt (Nat.zero_le _)).cutAt (Nat.zero_le _),by omega,?_⟩).mpr ?_⟩
  · intro z p
    have := window s u (by omega) p
    unfold k at *; omega
  have n := evenGround s u (by omega) g
  have u' := compareU (x:=x) s u (by omega)
  have h' := compareH (x:=x) s u (by omega)
  unfold duo at n u' h'
  rw [u',h']
  rcases w with w|⟨l,r',b,h,⟨p,m⟩,e⟩
  · exact .inl ⟨n,w⟩
  exact .inr ⟨l,r',b,h,⟨⟨⟨p,by unfold D k; omega⟩,by unfold D; omega⟩,fun i t q => m i t q.1.1⟩,
    by omega⟩

theorem test (s : Range a c) (u : Win a c r P) (f : FanLaw a c) (v : x≤c-2) :
    U a P x%2=1 ∨ pop P (a+k a c+x) (a+k a c+r)%2=1 := by
  have := reject s u f v
  by_cases e : U a P x%2=0
  · have k : pop P (a+k a c+x) (a+k a c+r)%2≠0 := fun g => this (.inl ⟨e,g⟩)
    omega
  omega

theorem short (s : Range a c) (u : Win a c r P) (f : FanLaw a c) : U a P (c-2)%2=1 := by
  have := u.lt
  have v := test (x:=c-2) s u f (by omega)
  rw [pop0 (by intro z i j; omega)] at v; omega

theorem far (s : Range a c) (u : Win a c r P) (f : FanLaw a c) :
    pop P (a+k a c) (a+k a c+r)%2=1 := by
  have v := test (x:=0) s u f (by omega)
  unfold U at v; rw [pop0 (by intro z i j; omega),Nat.add_zero] at v; omega

theorem minLow (s : Range a c) (u : Win a c r P) (f : FanLaw a c) :
    ∃ b, b<c-2 ∧ MinB a P b := by
  have e := short s u f
  obtain ⟨z,i,j,p,q⟩ := popMin (show U a P (c-2)≠0 by omega)
  refine ⟨z-a,by omega,by rwa [show a+(z-a)=z by omega],?_⟩
  intro t h; exact q _ (by omega) (by omega)

theorem least (s : Range a c) (u : Win a c r P) (f : FanLaw a c)
    (l : b<c-2) (m : MinB a P b) (v : t<r) (p : P (a+k a c+t)) : b≤t := by
  by_cases h : b≤t
  · exact h
  have g : ∀ y, y≤b → pop P (a+k a c+y) (a+k a c+r)%2=1 := by
    intro y i
    have z : U a P y=0 := by
      apply pop0; intro z j q w; exact m.2 (z-a) (by omega) (by rwa [show a+(z-a)=z by omega])
    have := test (x:=y) s u f (by omega)
    omega
  have e := g t (by omega)
  have d := g (t+1) (by omega)
  rw [←Nat.add_assoc] at d
  rw [Gap.add _ (j:=a+k a c+t+1) (by omega) (by omega),popSingle (x:=a+k a c+t)
    (by omega) (by omega) p (by intro z i j _; omega)] at e
  omega

theorem evenBad (s : Range a c) (u : Win a c r P) (f : FanLaw a c)
    (l : b<c-2) (m : MinB a P b) (e : b%2=0) :
    b<r ∧ P (a+k a c+b) := by
  have v := far s u f
  have z : U a P (b+1)=1 := by
    apply popSingle (by omega) (by omega) m.1
    intro t i j p
    by_cases h : t=a+b
    · exact h
    exact False.elim (m.2 (t-a) (by omega) (by rwa [show a+(t-a)=t by omega]))
  apply Classical.byContradiction; intro no
  have w : pop P (a+k a c+(b+1)) (a+k a c+r)=pop P (a+k a c) (a+k a c+r) := by
    have k' : ∀ y, a+k a c≤y → y<a+k a c+r → P y → a+k a c+(b+1)≤y := by
      intro y i j p
      have g := least (t:=y-(a+k a c)) s u f l m (by omega) (by
        rwa [show a+k a c+(y-(a+k a c))=y by omega])
      by_cases q : y=a+k a c+b
      · exact False.elim (no ⟨by omega,q ▸ p⟩)
      omega
    obtain ⟨y,i,j,p⟩ := popPoint (show pop P (a+k a c) (a+k a c+r)≠0 by omega)
    have := k' y i j p
    rw [Gap.add _ (l:=a+k a c) (j:=a+k a c+(b+1)) (by omega) (by omega),
      pop0 (l:=a+k a c) (by intro y i j p; have := k' y i (by omega) p; omega),Nat.zero_add]
  exact reject s u f (x:=b+1) (by omega) (.inr ⟨by omega,by omega,b,by omega,m,e⟩)

end
end EightHeadCore
