import FanPassTipSide
namespace Rim.Fans
open Interval
noncomputable section
variable {a c i x y z u v : Nat} {P Q : Board}
theorem EvenTip.mirror (s : Size a c) (h : EvenTip a c i v P)
    (q : P x) (b : a<x ∧ x<a+(i-1) ∨ 2*a<x ∧ x<2*a+(i-1)) :
    ∃ y, cut a c P x y ∧ EvenTip a c i v (duo a c P x y) := by
  have := s.width;have := s.offset;have := h.size;have := h.b.1;have := h.b.2.1
  have p : ∃ d, (d=a ∨ d=2*a) ∧ d+1≤x ∧ x<d+(i-1) ∧
      Kept P (Adj (d+1) (d+(i-1))) := by
    rcases b with b|b
    · exact ⟨a,.inl rfl,by omega,b.2,h.l⟩
    exact ⟨2*a,.inr rfl,by omega,b.2,h.j⟩
  obtain ⟨d,j,l,u,k⟩ := p
  obtain ⟨z,w,e,o⟩ := block ⟨l,u⟩ (by omega)
  have m := k _ _ e
  unfold Adj at e
  obtain ⟨y,py,b1⟩ : ∃ y, cut a c P x y ∧ (x=z ∧ y=w ∨ y=z ∧ x=w) := by
    rcases o with rfl|rfl
    · exact ⟨_,survives (m.mp q) (by omega) (by omega),.inl (by omega)⟩
    exact ⟨_,survives (m.mpr q) (by omega) (by omega),.inr (by omega)⟩
  have keep {t} (p : P t) (n : ¬D a c x t) (m : ¬D a c y t) : duo a c P x y t :=
    ⟨⟨p,n⟩,m⟩
  refine ⟨y,py,h.size,keep h.t (by unfold D;omega) (by unfold D;omega),
    missLate (missLate h.m (by omega)) (by omega),
    keep h.p (by unfold D;omega) (by unfold D;omega),
    keep h.d (by unfold D;omega) (by unfold D;omega),fun _ f => h.r _ f.1.1,?_,?_,
    ⟨fun f => h.gap.1 f.1.1,fun f => h.gap.2 f.1.1⟩,?_,
    h.b.double (keep h.b.2.2.1 (by unfold D;omega) (by unfold D;omega)),h.e⟩
  · intro t r p;have w := h.l _ _ p;unfold Adj at p
    rw [duo_eq,duo_eq,w];apply and_congr_right;intro _
    unfold Gone D;omega
  · intro t r p;have w := h.j _ _ p;unfold Adj at p
    rw [duo_eq,duo_eq,w];apply and_congr_right;intro _
    unfold Gone D;omega
  unfold duo far;rw [cPop (by omega) (by omega),cPop (by omega) (by omega)]
  exact h.f

theorem evenLoss (s : Size a c) (g : Legal a c P) (h : EvenTip a c i v P) : Lose a c P := by
  have := s.width;have := s.offset;have := h.size
  apply rule (I:=EvenTip a c i v) g (by intro z q;have := h.r _ q;omega) h
  intro Q u m ih
  refine ⟨safeB s u m.p,?_⟩
  intro x p
  have := m.r _ p
  have l := u.1 _ p;unfold second hole at l
  by_cases et : x=a-1
  · subst x
    apply (total (cutBound ..)).resolve_right
    intro f
    rcases (Ttest s u (by omega) m.r).mp f with w|⟨_,_,j,z,k,b,e⟩
    · have := m.f;omega
    have y : j=0 := by
      by_cases v : j=0
      · exact v
      exact False.elim (k.2.2 0 (by omega) m.p)
    have := b.unique m.b;have := m.e;have := grMiss s (by omega) m.m;omega
  by_cases ex : x=0
  · subst x;exact Play.exit ⟨survives m.t (by omega) (by omega),.inl (gone _ _ _ _)⟩
  by_cases ea : x<a
  · exact m.attack s u p (by omega) (by omega)
  by_cases eb : x=a
  · subst x;exact m.left s u
  by_cases side : x=2*a ∨ 2*a+1-c+i≤x ∧ x<2*a-1
  · exact m.across s u p side
  have ne : x≠a+(i-1) := fun e => m.gap.1 (e ▸ p)
  have ne2 : x≠2*a+(i-1) := fun e => m.gap.2 (e ▸ p)
  obtain ⟨y,q,h⟩ := m.mirror s p (by omega)
  exact Play.pick q (ih _ p _ q h)
#print axioms evenLoss
end
end Rim.Fans
