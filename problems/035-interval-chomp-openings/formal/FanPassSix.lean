import FanPassTrail
namespace Rim.Fans
open Interval
noncomputable section
variable {a c i x y z u v : Nat} {P Q : Board}
theorem oddTrail (s : Size a c) (g : Legal a c P) (h : trail a c P)
    (t : P (a-1)) (j : P a) (e : ground a c P%2=0) (n : ¬P 1)
    (f : far a c 1 P%2=1) (b : last a c 1 P v) (l : v%2=0)
    (flag : P (2*a) ↔ ¬P (2*a-1)) : Lose a c P := by
  have := s.width;have := s.offset
  have z := forceA s g j (x:=0) (by omega) (by unfold D;omega)
  have bv := b.2.1; have lv := b.1
  obtain ⟨u,w⟩ := clearF s g b.2.2.1 (by omega) (by omega)
  refine Play.all (safeB s g j) ?_
  intro x q
  have bx := h _ q
  have r := g.1 _ q;unfold second hole at r
  by_cases et : x=a-1
  · subst x
    apply (total (cutBound ..)).resolve_right
    intro p
    obtain ⟨_,y,d,yl⟩ := (h.T s g j e).mp p
    by_cases m : v<y
    · exact b.2.2.2 y m d.2.1 d.2.2.1
    exact d.2.2.2 v (by omega) bv b.2.2.1
  have tt := survives (a:=a) (c:=c) (x:=x) t (by omega) (by omega)
  by_cases ex : x=0
  · subst x;exact Play.exit ⟨tt,.inl (gone _ _ _ _)⟩
  by_cases ea : x<a
  · exact highAttack s g h t j e u w q (by omega) (by omega)
  by_cases eb : x=a
  · subst x
    by_cases d : P 2
    · exact Play.exit ⟨tt,.inr ⟨iff_of_false (fun p => n p.1)
        (fun m => m (survives d (by omega) (by omega))),gone _ _ _ _,
        fun p => by have := h _ p.1;omega⟩⟩
    have y := survives (a:=a) (c:=c) (x:=a) u (by omega) (by omega)
    refine Play.pick y (emptyOdd s (pair g _ _) (survives tt (by omega) (by omega))
      ?_ (survives (survives z (by omega) (by omega)) (by omega) (by omega))
      (iff_of_false (fun p => n p.1.1) (fun p => d p.1.1)) ?_)
    · rintro v ⟨⟨p,o⟩,u⟩;have := h _ p;unfold D at o u;omega
    have := grDrop (a:=a) (c:=c) y (by omega)
    rw [grSame (x:=a) (by omega)] at this;omega
  have pp := survives (a:=a) (c:=c) (x:=x) j (by omega) (by omega)
  have hx : trail a c (cut a c P x) := fun _ p => h _ p.1
  have ex' : ground a c (cut a c P x)%2=0 := by rwa [grSame (by omega)]
  by_cases tip : 2*a-1≤x
  · have goneTips : ∀ y, y=2*a ∨ y=2*a-1 → ¬cut a c P x y := by
      rintro y m ⟨p,d⟩;unfold D at d
      by_cases k : x=2*a
      · subst x;rw [show y=2*a-1 by omega] at p;exact flag.mp q p
      rw [show x=2*a-1 by omega] at q
      rw [show y=2*a by omega] at p;exact flag.mp p q
    have pv := survives (a:=a) (c:=c) (x:=x) b.2.2.1 (by omega) (by omega)
    refine Play.pick pv (groundFar s (pair g _ _) (survives tt (by omega) (by omega))
      (survives pp (by omega) (by omega)) (by rwa [grSame (by omega)]) ?_ ?_)
    · intro y p; have := h _ p.1.1
      have ne : ¬(y=2*a ∨ y=2*a-1) := fun m => goneTips _ m p.1
      unfold rim;omega
    have d := dPop (a:=a) (c:=c) (l:=2*a+1-c+1) (r:=2*a-1) (by omega) (by omega) (by omega) pv
    rw [cPop (x:=x) (by omega) (by omega)] at d;unfold far at *;omega
  have d := dPop (a:=a) (c:=c) (l:=2*a+1-c+1) (r:=2*a-1) (by omega) (by omega) (by omega) q
  have ff : far a c 1 (cut a c P x)%2=0 := by unfold far at *;omega
  by_cases m : P (2*a)
  · exact hx.shrink s (step g _) tt pp ex' ff (survives m (by omega) (by omega))
      (.inl rfl) (by rintro y (rfl|rfl) p;exact rfl;exact False.elim (flag.mp m p.1))
  exact hx.shrink s (step g _) tt pp ex' ff
    (survives (Classical.byContradiction (fun no => m (flag.mpr no))) (by omega) (by omega))
    (.inr rfl) (by rintro y (rfl|rfl) p;exact False.elim (m p.1);exact rfl)

theorem six (s : Size a c) (g : Legal a c P) (t : P (a-1)) (j : P a)
    (m : P (2*a)) (b : P (2*a-1)) (d : miss a c 1 P) (h : trail a c P)
    (f : far a c 1 P%2=0) : Lose a c P := by
  have := s.width;have := s.offset
  have e := grMiss s (by omega) d
  have n : ¬P 1 := fun p => (d _ (by omega)).mp p rfl
  refine Play.all (safeB s g j) ?_
  intro x q
  have bx := h _ q
  have r := g.1 _ q;unfold second hole at r
  by_cases et : x=a-1
  · subst x
    exact (total (cutBound ..)).resolve_right fun p => by have := ((h.T s g j e).mp p).1;omega
  have tt := survives (a:=a) (c:=c) (x:=x) t (by omega) (by omega)
  by_cases ex : x=0
  · subst x;exact Play.exit ⟨tt,.inl (gone _ _ _ _)⟩
  by_cases ea : x<a
  · exact highAttack s g h t j e ((d _ (by omega)).mpr (by omega))
      ((d _ (by omega)).mpr (by omega)) q (by omega) (by omega)
  by_cases eb : x=a
  · subst x
    exact Play.exit ⟨tt,.inr ⟨iff_of_false (fun p => n p.1)
      (fun k => k (survives ((d _ (by omega)).mpr (by omega)) (by omega) (by omega))),
      gone _ _ _ _,fun p => by have := h _ p.1;omega⟩⟩
  have pp := survives (a:=a) (c:=c) (x:=x) j (by omega) (by omega)
  have hx : trail a c (cut a c P x) := fun _ p => h _ p.1
  have ex' : ground a c (cut a c P x)%2=0 := by rwa [grSame (by omega)]
  by_cases tip : 2*a-1≤x
  · have ff : far a c 1 (cut a c P x)%2=0 := by unfold far;rw [cPop (by omega) (by omega)];exact f
    by_cases m' : x=2*a
    · subst x
      exact hx.shrink s (step g _) tt pp ex' ff (survives b (by omega) (by omega))
        (.inr rfl) (by rintro y (rfl|rfl) p;exact False.elim (gone _ _ _ _ p);exact rfl)
    have eq : x=2*a-1 := by omega
    subst x
    exact hx.shrink s (step g _) tt pp ex' ff (survives m (by omega) (by omega))
      (.inl rfl) (by rintro y (rfl|rfl) p;exact rfl;exact False.elim (gone _ _ _ _ p))
  have dr := dPop (a:=a) (c:=c) (l:=2*a+1-c+1) (r:=2*a-1) (by omega) (by omega) (by omega) q
  have ff : far a c 1 (cut a c P x)%2=1 := by unfold far at *;omega
  obtain ⟨v,vh⟩ := farEnd s ff
  by_cases vl : v%2=1
  · exact Play.pick tt ((hx.T s (step g _) pp ex').mpr ⟨ff,v,vh,vl⟩)
  have y := survives (a:=a) (c:=c) (x:=x) m (by omega) (by omega)
  refine Play.pick y (oddTrail s (pair g _ _) (fun _ p => h _ p.1.1)
    (survives tt (by omega) (by omega)) (survives pp (by omega) (by omega))
    (by rwa [grSame (by omega)]) (fun p => n p.1.1)
    (by unfold far;rw [cPop (by omega) (by omega)];exact ff)
    (v:=v) ⟨vh.1,vh.2.1,survives vh.2.2.1 (by have := vh.2.1;omega)
      (by have := vh.2.1;omega),fun _ k l p => vh.2.2.2 _ k l p.1⟩ (by omega)
    (iff_of_false (gone _ _ _ _) (fun p => p
      (survives (survives b (by omega) (by omega)) (by omega) (by omega)))))
#print axioms six
end
end Rim.Fans
