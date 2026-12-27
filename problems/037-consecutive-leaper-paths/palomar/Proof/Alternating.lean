module

public import Proof.Splice

@[expose] public section

namespace Thin

/-- Blocks with one mark and one intervening auxiliary per index. -/
structure Alternating (V : Type) where
  n : Nat
  mark : Nat → V
  aux : Nat → V
  pos : 0 < n
  marks : ∀ ⦃i j⦄, i < n → j < n → mark i = mark j → i = j
  auxs : ∀ ⦃i j⦄, i < n → j < n → aux i = aux j → i = j
  separate : ∀ ⦃i j⦄, i < n → j < n → mark i ≠ aux j

namespace Alternating

variable {V : Type} (D : Alternating V)

def list : Trace V where
  n := 2 * D.n
  f i := if i%2 = 0 then D.mark (i/2) else D.aux (i/2)
  pos := by have := D.pos; omega
  unique := by
    intro i j hi hj e
    have li : i/2 < D.n := by omega
    have lj : j/2 < D.n := by omega
    split at e <;> split at e
    · have := D.marks li lj e
      omega
    · exact False.elim (D.separate li lj e)
    · exact False.elim (D.separate lj li e.symm)
    have := D.auxs li lj e
    omega

theorem mark_at (i : Nat) : D.list.f (2*i) = D.mark i := by
  dsimp only [list]
  rw [ite_eq_left (by omega), show 2*i/2=i by omega]

theorem aux_at (i : Nat) : D.list.f (2*i+1) = D.aux i := by
  dsimp only [list]
  rw [ite_eq_right (by omega), show (2*i+1)/2=i by omega]

theorem contains {u : V} : D.list.Has u ↔ ∃ i, i < D.n ∧ (D.mark i = u ∨ D.aux i = u) := by
  constructor
  · rintro ⟨i,hi,rfl⟩
    change i < 2*D.n at hi
    refine ⟨i/2,by omega,?_⟩
    dsimp only [list]
    split
    · exact .inl rfl
    exact .inr rfl
  rintro ⟨i,hi,h|h⟩
  · exact ⟨2*i,show 2*i < 2*D.n by omega,(D.mark_at i).trans h⟩
  exact ⟨2*i+1,show 2*i+1 < 2*D.n by omega,(D.aux_at i).trans h⟩

def Follow (n i j : Nat) := i + 1 = j ∨ (i + 1 = n ∧ j = 0)

theorem paired {i : Nat} (hi : i < D.n) : D.list.Edge (D.mark i) (D.aux i) :=
  ⟨2*i,2*i+1,show 2*i < 2*D.n by omega,show 2*i+1 < 2*D.n by omega,
    .inl (.inl rfl),D.mark_at i,D.aux_at i⟩

theorem next {i j : Nat} (hi : i < D.n) (hj : j < D.n) (h : Follow D.n i j) :
    D.list.Edge (D.mark j) (D.aux i) :=
  ⟨2*j,2*i+1,show 2*j < 2*D.n by omega,show 2*i+1 < 2*D.n by omega,
    show Around (2*D.n) (2*j) (2*i+1) by unfold Follow at h; unfold Around Beside; omega,
    D.mark_at j,D.aux_at i⟩

theorem legal {R : V → V → Prop} (sym : ∀ ⦃x y⦄, R x y → R y x)
    (thisOne : ∀ i, i < D.n → R (D.mark i) (D.aux i))
    (following : ∀ i j, i < D.n → j < D.n → Follow D.n i j → R (D.mark j) (D.aux i)) :
    ∀ ⦃x y⦄, D.list.Edge x y → R x y := by
  have go (i j : Nat) (hi : i < 2*D.n) (hj : j < 2*D.n)
      (d : Around (2*D.n) i j) (even : i%2=0) : R (D.list.f i) (D.list.f j) := by
    unfold Around Beside at d
    dsimp only [list]
    rw [ite_eq_left even,ite_eq_right (by omega)]
    by_cases s : i/2 = j/2
    · rw [s]
      exact thisOne _ (by omega)
    exact following _ _ (by omega) (by omega) (by unfold Follow; omega)
  rintro _ _ ⟨i,j,hi,hj,d,rfl,rfl⟩
  change i < 2*D.n at hi
  change j < 2*D.n at hj
  change Around (2*D.n) i j at d
  by_cases ev : i%2=0
  · exact go i j hi hj d ev
  apply sym
  unfold Around Beside at d
  exact go j i hj hi (by unfold Around Beside; omega) (by omega)

end Alternating

/-- These are labels in one colour family. The inverse coordinates are
    checked in the physical board bridge. -/
inductive Site
| mark (i x : Nat)
| aux (k y : Nat)
deriving DecidableEq

open Site

def Reach (r x y : Nat) : Prop :=
  x + r = y ∨ y + r = x ∨ x + r + 1 = y ∨ y + r + 1 = x

def Near (r : Nat) : Site → Site → Prop
  | mark i x, aux k y => k ≤ i ∧ i ≤ k+1 ∧ Reach r x y
  | aux k y, mark i x => k ≤ i ∧ i ≤ k+1 ∧ Reach r x y
  | _, _ => False

theorem near_symm {r : Nat} : ∀ ⦃x y : Site⦄, Near r x y → Near r y x := by
  intro x y
  cases x <;> cases y <;> exact id

def Fits (a lo hi k : Nat) : Site → Prop
  | mark i x => i ≤ k ∧ lo ≤ x ∧ x < hi ∧ (i+x)%2 = a
  | aux l y => l < k ∧ lo ≤ y ∧ y < hi

structure Strip (r a lo hi k : Nat) (A : Trace Site) : Prop where
  inside : ∀ ⦃u⦄, A.Has u → Fits a lo hi k u
  covers : ∀ i x, i ≤ k → lo ≤ x → x < hi → (i+x)%2 = a → A.Has (mark i x)
  legal : ∀ ⦃u v⦄, A.Edge u v → Near r u v

variable {r a lo hi k b : Nat} {A B : Trace Site}

theorem Strip.disjoint (p : Strip r a lo b k A) (q : Strip r a b hi k B) :
    A.Apart B := by
  intro u hu hv
  have e := p.inside hu
  have f := q.inside hv
  cases u <;> simp only [Fits] at e f <;> omega

theorem Strip.merge {C : Trace Site} {x y z w : Site}
    (p : Strip r a lo b k A) (q : Strip r a b hi k B) (h : lo ≤ b) (j : b ≤ hi)
    (s : Trace.Swap A B C x y z w) (e : Near r x w) (f : Near r y z) :
    Strip r a lo hi k C := by
  refine ⟨?_,?_,s.legal near_symm p.legal q.legal e f⟩
  · intro v t
    rcases (s.mem _).1 t with u | u
    · have m := p.inside u
      cases v <;> simp only [Fits] at m ⊢ <;> omega
    have m := q.inside u
    cases v <;> simp only [Fits] at m ⊢ <;> omega
  intro i v li lv uv par
  rw [s.mem]
  by_cases h : v < b
  · exact .inl (p.covers i v li lv h par)
  exact .inr (q.covers i v li (by omega) uv par)

end Thin
