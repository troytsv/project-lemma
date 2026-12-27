import EvenQ
namespace EvenBase
open Interval
noncomputable section
variable {a c k d i j r t x y z n : Nat} {P Q : Board}

abbrev base (a c k : Nat) := Front a c (Physical.Board a c) (3*a+k)

theorem base.lower (s : base a c k P) : openRow a c P :=
  ⟨s.1,fun _ h => s.2.1 _ (by omega),s.2.2⟩

theorem base.high (g : Grid a c k d) (s : base a c k P) (l : 2*a≤x) (u : x<3*a+k) :
    P x := s.2.1 x u (fullAfter g.region l 0)

theorem beginCore (g : Grid a c k d) (f : base a c k P)
    (range : d≤t ∧ t≤k) (form : t=k ∨ t%2=1) :
    Core a c k d t (cut a c P (2*a+t)) := by
  have := g.row; have := g.four; have := g.wide
  refine ⟨f.lower.cutAt (by omega),range,form,?_,?_,?_⟩
  · intro y l u
    unfold cut D
    rw [and_iff_right (base.high g f l (by omega))]
    omega
  · intro y l u
    unfold cut D
    rw [and_iff_right (base.high g f (by omega) u)]
    omega
  intro y l p
  have h := p.2
  unfold D at h; unfold strip
  omega

theorem Core.keep (g : Grid a c k d) (s : Core a c k d t P)
    (h : reserve a k t x ∨ strip a c t x) :
    Core a c k d t (cut a c P x) := by
  have := g.row; have := g.left; have := g.four; have := g.wide
  have := g.even; have := g.par; have := s.range; have := s.form
  unfold reserve X Y Z strip at h
  refine ⟨s.front.cutAt (by omega),s.range,s.form,?_,?_,fun y l p => s.above y l p.1⟩
  · intro y l u
    have e := s.row y l u
    unfold cut D
    by_cases p : P y
    · simp only [p,true_and,or_true,and_true,true_iff] at e ⊢
      omega
    simp only [p,false_and,or_false] at e ⊢
    omega
  intro y l u
  have e := s.next y l u
  unfold cut D
  by_cases p : P y
  · simp only [p,true_and,or_true,and_true,true_iff] at e ⊢
    omega
  simp only [p,false_and,or_false] at e ⊢
  omega

theorem trial (g : Grid a c k d) (range : d≤t ∧ t<k) :
    Clearing a c off (Core a c k d t) (reserve a k t) (strip a c t) (4*a+t) := by
  have := g.row; have := g.left; have := g.four; have := g.wide
  refine ⟨?_,?_,?_,fun _ _ h => h,?_,fun _ s _ h _ => Core.keep g s h,?_⟩
  · intro x h; unfold reserve X Y Z strip at h; omega
  · intro x y h d; unfold reserve X Y Z strip at h; unfold D at d; omega
  · intro x y h l; unfold reserve X Y Z at l; unfold strip at h; unfold D; omega
  · intro P s x w
    rcases Core.available g s w with u|u|⟨e,_⟩
    · exact .inl u
    · exact .inr u
    omega
  intro P s y hy p
  unfold strip at hy
  refine ⟨3*a,.inr (.inl rfl),?_,?_⟩
  · apply s.front.2.2 _ p
    · obtain ⟨u,h,_⟩ := g.region
      exact ⟨by omega,(Physical.monoid h).mp ((member g.region _).mpr (by omega))⟩
    unfold D; omega
  intro z v; unfold strip at v; unfold D; omega

end
end EvenBase
