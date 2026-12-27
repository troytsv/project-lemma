import FixedReturn

namespace Fixed
open JournalSix Interval

/- The reply function is supplied once, including for the recursive calls.
   No condition on its period, inverse or order of the play is built in. -/
inductive React (a c : Nat) (f : Nat → Nat) : Board → Prop where
  | turns {P : Board} (legal : ∀ x, P x → remaining a c P x (f x))
      (again : ∀ x, P x → React a c f (remaining a c (remaining a c P x) (f x))) :
      React a c f P

variable {a c x y z : Nat} {P : Board} {f g : Nat → Nat}

theorem React.safe (q : React a c f P) (u : P x) : remaining a c P x (f x) := by
  cases q with
  | turns ok _ => exact ok _ u

theorem React.step (q : React a c f P) (u : P x) :
    React a c f (remaining a c (remaining a c P x) (f x)) := by
  cases q with
  | turns _ k => exact k x u

theorem React.noChild (q : React a c f P) (u : P x) :
    ¬React a c g (remaining a c P x) := by
  induction q generalizing x g with
  | turns ok _ ih =>
    intro k
    exact ih x u (k.safe (ok x u)) (g:=g) (k.step (ok x u))

theorem add (t : S a c x) (v : S a c y) : S a c (x+y) := by
  induction v with
  | empty => exact t
  | append _ i j ih => rw [← Nat.add_assoc]; exact S.append ih i j

theorem Hit.far (u : Hit a c x y) : x≤y := by
  obtain ⟨_,_,rfl⟩ := u
  omega

theorem Hit.trans (u : Hit a c x y) (v : Hit a c y z) : Hit a c x z := by
  obtain ⟨i,b,rfl⟩ := u
  obtain ⟨j,d,rfl⟩ := v
  exact ⟨_,add b d,(Nat.add_assoc _ _ _)⟩

theorem self (a c x : Nat) : Hit a c x x := ⟨0,.empty,rfl⟩

/- A reply below the attack would alone leave the same remainder.
   But playing that reply first is an allowed attack. -/
theorem React.back (q : React a c f P) (e : P x) : ¬Hit a c (f x) x := by
  intro h
  have eq : remaining a c (remaining a c P x) (f x) = remaining a c P (f x) := by
    funext y; apply propext
    exact ⟨fun t => ⟨t.1.1,t.2⟩,fun t => ⟨⟨t.1,fun v => t.2 (h.trans v)⟩,t.2⟩⟩
  have b := q.step e
  rw [eq] at b
  exact q.noChild (q.safe e).1 b

theorem React.covers (q : React a c f P) (u : P x) (v : P y)
    (b : Erased a c x (f x) (f y)) : Erased a c x (f x) y := by
  apply Classical.byContradiction
  intro h
  have e := (q.step u).safe (x:=y) ⟨⟨v,fun r => h (.inl r)⟩,fun r => h (.inr r)⟩
  exact b.elim e.1.1.2 e.1.2

theorem React.sameTarget (q : React a c f P) (u : P x) (v : P y)
    (same : f x=f y) : x≤y := by
  have k := q.covers u v (.inr (by rw [same]; exact self _ _ _))
  rcases k with k|k
  · exact k.far
  rw [same] at k
  exact q.back v k |>.elim

theorem React.inj (q : React a c f P) (u : P x) (v : P y)
    (same : f x=f y) : x=y :=
  Nat.le_antisymm (q.sameTarget u v same) (q.sameTarget v u same.symm)

/- Two replies never increase the label. Injectivity rules out strict descent. -/
theorem React.two (q : React a c f P) (u : P x) : f (f x)=x := by
  induction x using Nat.strongRecOn with
  | ind x ih =>
    have z := (q.safe u).1
    have t := (q.safe z).1
    have d := (q.covers z u (.inl (self _ _ _))).resolve_left (q.back u) |>.far
    by_cases h : f (f x)<x
    · exact q.inj t u (q.inj (q.safe t).1 z (ih _ h t))
    omega

theorem React.fixed (q : React a c f P) : Fixed a c P f := by
  refine ⟨⟨fun _ u => (q.safe u).1,fun _ u => q.two u,?_⟩,
    fun _ u => (q.safe u).2,?_⟩
  · intro x u t
    exact (q.safe u).2 (by rw [t]; exact self _ _ _)
  intro x y u v e
  exact q.covers u (q.safe v).1 (by rw [q.two v]; exact e)

theorem fin (q : Fixed a c P f) (n : Nat) (h : ∀ x, P x → x<n) :
    React a c f P := by
  induction he : count P n using Nat.strongRecOn generalizing P with
  | ind k ih =>
    refine .turns (fun x u => ⟨q.mate _ u,q.legal _ u⟩) ?_
    intro x u
    let R := remaining a c (remaining a c P x) (f x)
    have sub : ∀ z, R z → P z := fun _ e => e.1.1
    have step := size_down sub u (show ¬R x from fun t => t.1.2 (self _ _ _)) n (h x u)
    rw [he] at step
    exact ih _ step (q.after u) (fun z v => h _ (sub z v)) rfl

theorem blind (lt : c<a) : React a c f P ↔ Fixed a c P f := by
  refine ⟨React.fixed,?_⟩
  intro q
  refine .turns (fun x u => ⟨q.mate _ u,q.legal _ u⟩) ?_
  intro x u
  apply fin (q.after u) (x+a*a)
  rintro z ⟨⟨_,g⟩,_⟩
  exact Nat.lt_of_not_ge (fun t => g ⟨z-x,above lt (by omega),by omega⟩)

end Fixed
