import DuoPassRoute
namespace Screen.DuoPass
open Interval Layers
noncomputable section
variable {a c r m i b j x y : Nat} {P Q W : Board}

variable {u v : Nat}

/-- Every call in this interface is below 5a. -/
structure Fifth (a c m : Nat) : Prop where
  outer : ∀ x, active a m x → bare a c x →
    (D a c x (5*a+1) ∨ D a c (outerMove a m x) (5*a+1)) →
    Loss a c off (clip (5*a) (duo a c (bare a c) x (outerMove a m x)))
  exits : ∀ u v, joints m u v → ∀ x, 4*a-m≤x → x≤4*a →
    ¬Loss a c off (clip (5*a) (cut a c (upon a c (strand a m u v)) x))
  inner : ∀ u v, joints m u v → ∀ x, bandMove a m x → strand a m u v x →
    Loss a c off (clip (5*a) (duo a c (upon a c (strand a m u v)) x (innerMove a m u v x)))

theorem Fifth.rest (s : Params a c r m) (h : 10≤m) (g : Fifth a c m) (e : joints m u v) :
    Loss a c off (upon a c (strand a m u v)) := by
  have := s.cm; have := s.away; have := s.length
  apply recursion.mpr
  refine ⟨fun z => z,?_⟩
  rintro ⟨x,p,w⟩
  by_cases b : bandMove a m x
  · obtain ⟨j,t⟩ := strandBound s h e b
    have k := g.inner _ _ e x b p.1
    rw [dropClip t] at k
    exact (recursion.mp w).2 ⟨_,j,k⟩
  unfold bandMove at b
  by_cases l : 4*a-m≤x
  · apply g.exits _ _ e x l (by omega)
    rw [dropClip]
    · exact w
    intro y f
    rcases f.1.1 with k|k
    · exact k.1
    have := f.2; unfold D at this; omega
  exact lowAttack s h (strandClosed s h e).valid (by omega) ⟨p,w⟩

theorem Fifth.turn (s : Params a c r m) (h : 10≤m) (g : Fifth a c m) (e : active a m x)
    (p : bare a c x) : Loss a c off (duo a c (bare a c) x (outerMove a m x)) := by
  by_cases d : D a c x (5*a+1) ∨ D a c (outerMove a m x) (5*a+1)
  · have k := g.outer _ e p d
    rw [dropClip] at k
    · exact k
    intro z q
    rcases bareRange q.1.1 with t|t
    · exact t.1
    subst z
    exact False.elim (d.elim q.1.2 q.2)
  obtain ⟨u,v,t,j⟩ := pivot s h e p (fun q => d (.inl q)) (fun q => d (.inr q))
  have f : duo a c (bare a c) x (outerMove a m x)=upon a c (strand a m u v) := by
    generalize outerMove a m x=z at j ⊢
    rcases j with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact pivotShape s h t
    rw [Layers.swap]
    exact pivotShape s h t
  rw [f]
  exact g.rest s h t

theorem Fifth.lift (s : Params a c r m) (h : 10≤m) (g : Fifth a c m)
    (w : inside (6*a+2-m) (6*a) W) (e : pop W (6*a+2-m) (6*a)%2=0) :
    Loss a c off (board a c 2 2 1 2 W nil) := by
  have := s.length; have := s.away
  have lo : ∀ x, bare a c x → x<6*a+2-m := by
    intro x p; have := bareRange p; omega
  have f : board a c 2 2 1 2 W nil=augment (bare a c) W := by
    funext x; apply propext; simp only [board,nil,augment,bare,or_false,or_assoc]
  rw [f]
  apply carry lo (by omega) w e _ (by omega)
  intro V v _ x p
  by_cases d : active a m x
  · have k := legal s h d p
    exact clearing v k.2 k.1 (g.turn s h d p)
  unfold active at d
  exact fun z => lowAttack s h (extendBoard s h v) (by omega) ⟨.inl p,z⟩

#print axioms Fifth.rest
#print axioms Fifth.turn
#print axioms Fifth.lift

end
end Screen.DuoPass

