import DuoPassReply
namespace Screen.DuoPass
open Interval Layers
noncomputable section
variable {a c r m i b j x y : Nat} {P Q W : Board}

/-- The B0 reply at X2 and two fixed end replies. Coordinates are physical. -/
structure Two (a c m : Nat) : Prop where
  even : ∀ W : Board, (∀ y, W y → 6*a+2-m≤y ∧ y<6*a) →
    pop W (6*a+2-m) (6*a)%2=0 → Loss a c off (board a c 2 2 1 2 W nil)
  edge : ∀ x, (x=m-1 ∨ x=m-2) →
    Loss a c off (board a c 2 x 0 2 (atPt (6*a+x-m)) (both a))

theorem hasZ (s : Params a c r m) (v : slot m i) (Q : Board)
    (h : x=r ∨ x=r+1) :
    zs a m i Q (base a m+x) ↔ Q x := by
  have := s.length; have := s.size; have := s.away
  unfold slot at v
  unfold zs; rw [Nat.add_sub_cancel_left]
  unfold base
  exact (and_iff_right (by omega)).trans (and_iff_right (by omega))

theorem hasC (s : Params a c r m) (v : slot m i) (Q : Board)
    (h : x=r+2 ∨ x=r+3) :
    cs a m i Q (base a m+x) ↔ Q x := by
  have := s.length; have := s.size; have := s.away
  unfold slot at v
  unfold cs; rw [Nat.add_sub_cancel_left]
  unfold base
  exact (and_iff_right (by omega)).trans (and_iff_right (by omega))

theorem two (s : Params a c r m) (large : 6≤m) (g : Two a c m)
    (Q : Board) (p : Loss a c off (cut a c (seed a c m Q) (4*a+2))) :
    strip r m Q%2=1 ∧ ¬((Q r ∨ Q (r+1)) ∧ Q (r+2) ∧ Q (r+3)) := by
  have v : slot m 2 := by unfold slot; omega
  rw [root s v] at p
  change Loss a c off (start a c m 2 Q) at p
  constructor
  · apply Classical.byContradiction
    intro h
    refine reject p (bzero s v Q) (g.even _ (fun _ w => ⟨w.1,w.2.1⟩) ?_)
    rw [countTwo s]; omega
  rintro ⟨w,u,t⟩
  have c0 := (hasC s v Q (Or.inl rfl)).mpr u
  have c1 := (hasC s v Q (Or.inr rfl)).mpr t
  have := s.length; have := s.away
  obtain ⟨x,e,b,f⟩ : ∃ x, (x=m-1 ∨ x=m-2) ∧ zs a m 2 Q (6*a+x-m) ∧
      ∀ y, 6*a+x-m<y → ¬zs a m 2 Q y := by
    by_cases q : Q (r+1)
    · refine ⟨m-1,.inl rfl,?_,?_⟩
      · rw [show 6*a+(m-1)-m=base a m+(r+1) by unfold base; omega]
        exact (hasZ s v Q (.inr rfl)).mpr q
      intro y l k; have := k.2.1; omega
    refine ⟨m-2,.inr rfl,?_,?_⟩
    · rw [show 6*a+(m-2)-m=base a m+r by unfold base; omega]
      exact (hasZ s v Q (.inl rfl)).mpr (w.resolve_right q)
    intro y l k
    have := k.2.1
    rw [show y=base a m+(r+1) by unfold base; omega] at k
    exact q ((hasZ s v Q (.inr rfl)).mp k)
  refine reject p (second s v Q (x:=x) (by omega) (by omega) (by omega) ?_ ?_) (g.edge x e)
  · intro y
    constructor
    · rintro ⟨d,u'⟩
      have := d.1
      have l : y≤6*a+x-m := Nat.le_of_not_gt (fun h => f _ h d)
      unfold atPt; omega
    intro yx; unfold atPt at yx; subst y
    exact ⟨b,.inr (Nat.le_refl _)⟩
  intro y
  constructor
  · rintro ⟨k,_⟩; exact ⟨k.1,k.2.1⟩
  intro k
  unfold both at k
  refine ⟨?_,by omega⟩
  rcases show y=base a m+(r+2) ∨ y=base a m+(r+3) by unfold base; omega with h|h
  · rwa [h]
  rwa [h]

#print axioms two

end
end Screen.DuoPass

