module

public import Proof.PeelBox
public import Proof.Circuit

@[expose] public section

namespace ThinWrap.Peel

variable {A : V → Prop} {s t : V}

private theorem unique_predecessor {E : V → V → Prop} (e : Trace A s t E)
    {x y z : V} (a : E x z) (b : E y z) : x = y := by
  have ns : z ≠ s := by
    intro h
    subst z
    exact e.first a
  obtain ⟨_,prev⟩ := e.prev (e.valid a).2.1 ns
  exact ((prev x).1 a).trans ((prev y).1 b).symm

/-- A valid prefix reaches every vertex. In particular it reaches the terminal
    vertex in finitely many steps, even without a bound on the ambient set. -/
theorem Rope.ordered (L : Rope A s t) :
    ∃ Q : Thin.Trace V, Q.first = s ∧ Q.last = t ∧ (∀ x, Q.Has x ↔ A x) ∧
      ∀ ⦃x y⦄, Q.Step x y → diag x y := by
  obtain ⟨E,e⟩ := L
  have advance (x : V) : ∃ u, ∀ y, E x y → u = y := by
    by_cases h : ∃ y, E x y
    · obtain ⟨y,xy⟩ := h
      have nt : x ≠ t := by
        intro eq
        subst x
        exact e.last xy
      obtain ⟨u,hu⟩ := e.next (e.valid xy).1 nt
      exact ⟨u,fun z xz => ((hu z).1 xz).symm⟩
    exact ⟨x,fun y xy => False.elim (h ⟨y,xy⟩)⟩
  let f : Nat → V := Nat.rec (motive := fun _ => V) s
    (fun _ x => Classical.choose (advance x))
  have follows (i : Nat) (y : V) (p : E (f i) y) : f (i+1) = y :=
    Classical.choose_spec (advance (f i)) y p
  let P (x : V) := ∃ i, (∀ k, k < i → E (f k) (f (k+1))) ∧ f i = x
  have start : P s := ⟨0,fun k hk => False.elim (by omega),rfl⟩
  have stable (x y : V) (xy : E x y) : P x ↔ P y := by
    constructor
    · rintro ⟨i,ok,rfl⟩
      have fy := follows i y xy
      refine ⟨i+1,?_,fy⟩
      intro k hk
      by_cases h : k = i
      · subst k
        rw [fy]
        exact xy
      exact ok k (by omega)
    rintro ⟨i,ok,rfl⟩
    cases i with
    | zero => exact False.elim (e.first xy)
    | succ i =>
      exact ⟨i,fun k hk => ok k (by omega),unique_predecessor e (ok i (by omega)) xy⟩
  have reached (x : V) (hx : A x) : P x := (e.constant P stable x hx).2 start
  obtain ⟨n,walk,finish⟩ := reached t e.right
  -- Equal visits pull back to equal predecessors until one visit is at s.
  have inj : ∀ i j : Nat, i ≤ n → j ≤ n → f i = f j → i = j := by
    intro i
    induction i with
    | zero =>
      intro j _ hj eq
      cases j with
      | zero => rfl
      | succ j =>
        have a := walk j (by omega)
        change f 0 = f (j+1) at eq
        rw [← eq] at a
        exact False.elim (e.first a)
    | succ i ih =>
      intro j hi hj eq
      have a := walk i (by omega)
      change f (i+1) = f j at eq
      rw [eq] at a
      cases j with
      | zero => exact False.elim (e.first a)
      | succ j =>
        have b := walk j (by omega)
        exact congrArg Nat.succ (ih j (by omega) (by omega) (unique_predecessor e a b))
  let Q : Thin.Trace V := {
    n := n+1
    f := f
    pos := by omega
    unique := by
      intro i j hi hj eq
      exact inj i j (by omega) (by omega) eq
  }
  refine ⟨Q,rfl,?_,?_,?_⟩
  · change f (n+1-1) = t
    rw [Nat.add_sub_cancel]
    exact finish
  · intro x
    constructor
    · rintro ⟨i,hi,rfl⟩
      change i < n+1 at hi
      cases i with
      | zero => exact e.left
      | succ i => exact (e.valid (walk i (by omega))).2.1
    intro hx
    obtain ⟨i,ok,eq⟩ := reached x hx
    have bound : i < n+1 := by
      by_cases h : n < i
      · have a := ok n h
        rw [finish] at a
        exact False.elim (e.last a)
      omega
    exact ⟨i,bound,eq⟩
  rintro x y ⟨i,j,hi,hj,h,rfl,rfl⟩
  change i < n+1 at hi
  change j < n+1 at hj
  change diag (f i) (f j)
  rcases h with p | p
  · rw [← p]
    exact (e.valid (walk i (by omega))).2.2
  rw [← p]
  exact (e.valid (walk j (by omega))).2.2.flip

/-- Interface matching the finiteness assumption for undirected circuits. -/
theorem Rope.list (L : Rope A s t)
    (small : ∃ N : Nat, ∀ f : Nat → V, (∀ i, i < N → A (f i)) →
      ∃ i j, i < j ∧ j < N ∧ f i = f j) :
    ∃ Q : Thin.Trace V, Q.first = s ∧ Q.last = t ∧ (∀ x, Q.Has x ↔ A x) ∧
      ∀ ⦃x y⦄, Q.Step x y → diag x y :=
  small.elim fun _ _ => L.ordered

end ThinWrap.Peel

theorem Thin.Trace.two_steps {W : Type} {Q : Thin.Trace W} {x : W}
    (v : Q.Has x) (u : x ≠ Q.first) (w : x ≠ Q.last) :
    ∃ y z, y ≠ z ∧ Q.Step x y ∧ Q.Step x z := by
  obtain ⟨i,hi,rfl⟩ := v
  have left : i ≠ 0 := fun h => u (congrArg Q.f h)
  have right : i ≠ Q.n-1 := fun h => w (congrArg Q.f h)
  have hp : i-1 < Q.n := by omega
  have hq : i+1 < Q.n := by omega
  have ne : i-1 ≠ i+1 := by omega
  exact ⟨Q.f (i-1),Q.f (i+1),fun h => ne (Q.unique hp hq h),
    ⟨i,i-1,hi,hp,.inr (by omega),rfl,rfl⟩,
    ⟨i,i+1,hi,hq,.inl rfl,rfl,rfl⟩⟩
