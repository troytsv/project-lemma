import FanPassRules
namespace Rim.Fans
open Interval
noncomputable section
variable {a c i x y z u v : Nat} {P Q : Board}
theorem emptyOdd (s : Size a c) (g : Legal a c P) (t : P (a-1))
    (b : ∀ z, P z → z<a) (z : P 0) (e : P 1 ↔ P 2)
    (n : ground a c P%2=1) : Lose a c P := by
  have := s.offset;have := s.width
  have r : small a 0 P := fun _ p => .inl (b _ p)
  have w : rows a c 0 P := fun _ p => .inl (b _ p)
  refine Play.all (fun u => u.2.elim (fun v => v z) (fun v => ?_)) ?_
  · have d := v.1
    by_cases h : P 1
    · exact d.mp h (e.mp h)
    exact h (d.mpr (mt e.mpr h))
  intro x p
  by_cases j : x=a-1
  · subst x; exact noT s g (by omega) w (by omega) (by rw [vanish s r];simp)
  have := g.1 _ p; unfold second hole at this
  have := b _ p
  have l : x<a-c := by omega
  exact byT s (step g _) (survives t (by omega) (by omega)) (i:=0) (by omega)
    (fun _ q => r _ q.1) (by have := grDrop p l;omega)
    (by unfold low;rw [pop0 (by intros;omega)])

theorem singleton (s : Size a c) (g : Legal a c P) (t : P (a-1)) (p : P a)
    (b : ∀ z, P z → z≤a) (n : ground a c P%2=0) : Lose a c P := by
  have := s.offset;have := s.width
  apply rule (I:=fun Q => Q (a-1) ∧ Q a ∧ (∀ z, Q z → z≤a) ∧ ground a c Q%2=0)
    g (by intro z q;have := b _ q;omega) ⟨t,p,b,n⟩
  rintro Q u ⟨t,p,b,n⟩ ih
  refine ⟨safeB s u p,?_⟩
  intro x q
  have l := u.1 _ q;unfold second hole at l
  have := b _ q
  by_cases et : x=a-1
  · subst x
    have r : small a 1 Q := fun _ h => .inl (by have := b _ h;omega)
    have e : low a 1 Q=1 := popSingle (by omega) (by omega) p (by intros;omega)
    exact noT s u (by omega) (fun _ h => (r _ h).imp_right Or.inr) (by omega)
       (by rw [vanish s r];simp)
  by_cases ea : x=a
  · subst x
    exact byT s (step u _) (survives t (by omega) (by omega)) (i:=0) (by omega)
      (fun _ h => .inl (by have := b _ h.1;have := h.2;unfold D at this;omega))
      (by rwa [grSame (by omega)]) (by unfold low;rw [pop0 (by intros;omega)])
  have k : x<a-c := by omega
  have tt := survives (a:=a) (c:=c) (x:=x) t (by omega) (by omega)
  by_cases ex : x=0
  · subst x
    exact Play.exit ⟨tt,.inl (gone _ _ _ _)⟩
  have pp := survives (a:=a) (c:=c) (x:=x) p (by omega) (by omega)
  by_cases j : ∃ y, 0<y ∧ y<a-c ∧ cut a c Q x y
  · obtain ⟨y,lo,hi,v⟩ := j
    exact Play.pick v (ih x q y v ⟨survives tt (by omega) (by omega),
      survives pp (by omega) (by omega),fun _ h => b _ h.1.1,
      by have := grTwo q k v hi;omega⟩)
  apply Play.pick pp
  have smallQ : ∀ y, duo a c Q x a y → y=0 ∨ y=a-1 := by
    intro y h
    have := b y h.1.1; have w := u.1 _ h.1.1;unfold second hole at w
    have ne : y≠a := fun d => h.2 (.inl d.symm)
    exact Classical.byContradiction (fun f => j ⟨y,by omega,by omega,h.1⟩)
  exact emptyOdd s (pair u _ _) (survives tt (by omega) (by omega))
    (fun y h => by have := smallQ y h;omega)
    (survives (forceA s (step u _) pp (by omega) (by unfold D;omega)) (by omega) (by omega))
    (iff_of_false (by intro h;have := smallQ _ h;omega) (by intro h;have := smallQ _ h;omega))
    (by rw [grSame (by omega)];have := grDrop q k;omega)
#print axioms singleton
end
end Rim.Fans
