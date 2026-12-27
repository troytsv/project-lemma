import INotchFree
namespace Isle
open Interval Layers EvenH
noncomputable section
variable {a c r d x y b i j l k t v z n m s q u w p : Nat} {P Q : Board}

/-- The penultimate C is counted while locked. If it is the only
    available contribution except its lock, play the lock first. -/
def charged (a r s t x : Nat) :=
  (a+s≤x ∧ x<a+r) ∨ x=2*a ∨ x=2*a+(t-1) ∧ t+1=s
def price (a r s t : Nat) := tally (3*a) (charged a r s t)
def funds (a t : Nat) (P : Board) := pop P (3*a) (3*a+t)

theorem Notch.less (g : Zone a c r d m s) (b : Notch a c r d s t P)
    (v : nearSide a r s t P x) (p : P x) :
    price a r s t (cut a c P x)+1=price a r s t P := by
  have := g.eq; have := g.len; have := g.wideI; have := g.big
  have := g.even; have := g.par; have := g.step; have := g.band
  have := b.enough; have := b.short
  unfold nearSide extra at v
  apply tally.take (by omega) _ p
  · intro y l u; unfold charged at l; unfold D at u; omega
  unfold charged; omega

theorem Notch.lessD (g : Zone a c r d m s) (b : Notch a c r d s t P)
    (v : farSide a t x) (p : P x) :
    funds a t (cut a c P x)+1=funds a t P ∧ price a r s t (cut a c P x)=price a r s t P := by
  have := g.eq; have := g.len; have := g.wideI; have := g.big
  have := g.even; have := g.par; have := g.step; have := g.band
  have := b.short
  refine ⟨popDrop v.1 v.2 p ?_,?_⟩
  · intro z u h; have := v.1; have := v.2; exact and_congr_right fun _=>by unfold D; omega
  apply popEq
  intro z l h; exact and_congr_right fun _=>before (by have := v.1; omega)

theorem Notch.pay (g : Zone a c r d m s) (b : Notch a c r d s t P)
    (o : price a r s t P%2=1) :
    ∃ x, P x ∧ nearSide a r s t P x ∧ funds a t (cut a c P x)=0 := by
  have := g.eq; have := g.len; have := g.wideI; have := g.big
  have := g.even; have := g.par; have := g.step; have := g.band
  have := b.enough; have := b.short
  by_cases y : P (2*a)
  · exact ⟨_,y,.inr (.inl rfl),pop0 (by intro j l h u; exact u.2 (by unfold D; omega))⟩
  have z (x : Nat) : funds a t (cut a c P x)=0 :=
    pop0 (by intro j l h u; exact y (b.front.2.2 _ u.1 _ (.inr (by omega)) (by unfold D; omega)))
  obtain ⟨x,u,p⟩ := tally.atPoint (show price a r s t P≠0 by omega)
  by_cases h : T a P s
  · exact ⟨a+s,h,.inl ⟨by omega,by omega⟩,z _⟩
  refine ⟨_,p,?_,z _⟩
  rcases u with v|v|v
  · exact .inl v
  · exact .inr (.inl v)
  exact .inr (.inr ⟨v.1,v.2,h⟩)
end
end Isle
