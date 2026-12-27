import NearLineMiddleHighAWindow
namespace NearPass.High
open Interval NearRim
noncomputable section
variable {a c i j x y z b r t : Nat} {P : Board}

theorem reject (s : Size a c) (u : Win a c r P) (f : FanLaw a c) (v : x≤c-2)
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

theorem test (s : Size a c) (u : Win a c r P) (f : FanLaw a c) (v : x≤c-2) :
    U a P x%2=1 ∨ pop P (a+k a c+x) (a+k a c+r)%2=1 := by
  have := reject s u f v
  by_cases e : U a P x%2=0
  · have k : pop P (a+k a c+x) (a+k a c+r)%2≠0 := fun g => this (.inl ⟨e,g⟩)
    omega
  omega

theorem short (s : Size a c) (u : Win a c r P) (f : FanLaw a c) : U a P (c-2)%2=1 := by
  have := u.lt
  have v := test (x:=c-2) s u f (by omega)
  rw [pop0 (by intro z i j; omega)] at v; omega

theorem far (s : Size a c) (u : Win a c r P) (f : FanLaw a c) :
    pop P (a+k a c) (a+k a c+r)%2=1 := by
  have v := test (x:=0) s u f (by omega)
  unfold U at v; rw [pop0 (by intro z i j; omega),Nat.add_zero] at v; omega

theorem minLow (s : Size a c) (u : Win a c r P) (f : FanLaw a c) :
    ∃ b, b<c-2 ∧ MinB a P b := by
  have e := short s u f
  obtain ⟨z,i,j,p,q⟩ := popMin (show U a P (c-2)≠0 by omega)
  refine ⟨z-a,by omega,by rwa [show a+(z-a)=z by omega],?_⟩
  intro t h; exact q _ (by omega) (by omega)

theorem least (s : Size a c) (u : Win a c r P) (f : FanLaw a c)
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

theorem evenBad (s : Size a c) (u : Win a c r P) (f : FanLaw a c)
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

#print axioms least
#print axioms evenBad
end
end NearPass.High
