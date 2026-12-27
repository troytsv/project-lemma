import EvenX
namespace EvenBase
open Interval
noncomputable section
variable {a c k d i j r t x y z n : Nat} {P Q : Board}

/-- A remaining or already-played X makes no difference to generator replies. -/
theorem invisible (g : Grid a c k d) (f : openRow a c P) (h : x<2*a) :
    goodAt a c off (cut a c P (X a k)) x ↔ goodAt a c off P x := by
  have := g.row; have := g.four; have := g.wide
  by_cases p : P x
  · have d : D a c x (X a k) := by
      obtain ⟨q,w⟩ := f.1 _ p
      rw [←Physical.monoid g.region.2.1,member g.region] at w
      unfold D X; omega
    have e : cut a c (cut a c P (X a k)) x=cut a c P x := by
      funext z; apply propext
      exact ⟨fun v => ⟨v.1.1,v.2⟩,fun v => ⟨⟨v.1,fun t => v.2 (D.trans d t)⟩,v.2⟩⟩
    rw [goodAt,goodAt,e,and_iff_right (show cut a c P (X a k) x from
      ⟨p,by unfold D X; omega⟩),and_iff_right p]
  exact iff_of_false (fun w => p w.1.1) (fun w => p w.1)

theorem bar (g : Grid a c k d) (f : base a c k P) (l : 2*a≤x)
    (w : goodAt a c off P x) : ¬early a c (cut a c (cut a c P (2*a+k)) x) := by
  rintro ⟨z,u,h⟩
  change goodAt a c off (duo a c P (X a k) x) z at h
  rw [swapped] at h
  exact answer ((invisible g (f.lower.cutAt l) u).mp h) w.2

theorem options (g : Grid a c k d) (f : base a c k P)
    (lo : x<3*a+k) (w : goodAt a c off P x) :
    x=X a k ∨ ∃ j, d≤j ∧ j<k ∧ j%2=1 ∧ x=2*a+j := by
  have := g.row; have := g.left; have := g.four; have := g.wide
  have := g.even; have := g.par
  have s := beginCore g f (t:=k) (by omega) (.inl rfl)
  have l : 2*a≤x := by
    apply Nat.le_of_not_gt; intro u
    exact Core.quiet g s ⟨x,u,(invisible g f.lower u).mpr w⟩
  have z := bar g f l w
  by_cases h : x<3*a
  · obtain ⟨r,rfl⟩ : ∃ r,x=2*a+r := ⟨x-2*a,by omega⟩
    by_cases e : r=k
    · exact .inl (by unfold X; omega)
    by_cases b : k<r
    · exact False.elim (z (Core.markB g s b (by omega)))
    by_cases o : d≤r ∧ r%2=1
    · exact .inr ⟨r,o.1,by omega,o.2,rfl⟩
    exact False.elim (z (Core.markA (r:=r) g s (by omega) e (by omega)))
  by_cases h0 : x=3*a
  · subst x
    exact False.elim (answer (endY g f (t:=k-1) (by omega)) w.2)
  obtain ⟨j,rfl⟩ : ∃ j,x=3*a+j := ⟨x-3*a,by omega⟩
  exact False.elim (z (Core.markQ (j:=j) g s (by omega) (by omega) (by intro; omega)))

theorem firstLaw (g : Grid a c k d) (f : base a c k P) (lo : x<3*a+k) :
    goodAt a c off P x ↔
      (x=2*a+k ∧ endRange a c k P%2=1 ∧ ¬P (4*a+k-1)) ∨
      ∃ t, d≤t ∧ t+1<k ∧ t%2=1 ∧ x=2*a+t ∧ tail a c t P%2=0 := by
  constructor
  · intro w
    rcases options g f lo w with e|⟨t,l,h,o,rfl⟩
    · subst x; exact .inl ⟨rfl,(xLaw g f).mp w⟩
    have v := (primary g f ⟨l,h⟩ o).mp w
    exact .inr ⟨t,l,v.1,o,rfl,v.2⟩
  rintro (⟨rfl,h⟩|⟨t,l,h,o,rfl,v⟩)
  · exact (xLaw g f).mpr h
  exact (primary g f ⟨l,by omega⟩ o).mpr ⟨h,v⟩
#print axioms firstLaw
end
end EvenBase
