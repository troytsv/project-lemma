import FanPassOddAttack
namespace Rim.Fans
open Interval
noncomputable section
variable {a c i x y z u v : Nat} {P Q : Board}
theorem oddLoss (s : Size a c) (g : Legal a c P) (h : Side a c v P)
    (w : mode a c P) : Lose a c P := by
  have := s.width;have := s.offset
  apply rule (I:=family a c v) g (by intro z p;have := h.shape _ p;omega) ⟨h,w⟩
  rintro Q u ⟨m,d⟩ ih
  refine ⟨safeB s u m.l,?_⟩
  intro x p
  have b := m.shape _ p;have k := u.1 _ p;unfold second hole at k
  by_cases et : x=a-1
  · subst x
    by_cases e : ground a c Q%2=1
    · apply Play.pick (survives m.o (by omega) (by omega))
      rw [←show duo a c Q 1 (a-1) = cut a c (cut a c Q (a-1)) 1 from swapped ..]
      exact m.exit s u (.inl ⟨e,.inl rfl⟩)
    apply Play.pick (survives m.r (by omega) (by omega))
    rw [←show duo a c Q (a+1) (a-1) = cut a c (cut a c Q (a-1)) (a+1) from swapped ..]
    exact m.exit s u (.inr ⟨by omega,rfl⟩)
  have t := survives (a:=a) (c:=c) (x:=x) m.t (by omega) (by omega)
  by_cases ex : x=0
  · subst x;exact Play.exit ⟨t,.inl (gone _ _ _ _)⟩
  by_cases eb : x=1 ∨ x=a ∨ x=a+1
  · by_cases f : parityExit a c Q x
    · exact Play.pick t (m.exit s u f)
    exact m.clear s u (by unfold parityExit at f;omega)
  by_cases fi : 2*a+1-c+2≤x ∧ x<2*a-1
  · exact m.farMove s u p fi.1 fi.2
  by_cases j : 2*a≤x
  · obtain ⟨y,q,w⟩ := m.cMove s u p j d
    exact Play.pick q (ih x p y q w)
  have ne : x≠2 := fun e => m.d (e ▸ p)
  by_cases f : far a c 2 (cut a c Q x)%2=0
  · exact m.big s u p (by omega) (by omega) d f
  obtain ⟨y,q,w⟩ := m.small s u p (by omega) (by omega) d (by omega)
  exact Play.pick q (ih x p y q w)
#print axioms oddLoss
end
end Rim.Fans
