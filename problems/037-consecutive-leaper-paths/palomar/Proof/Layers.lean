module

public import Proof.Roof
public import Proof.Level

@[expose] public section

namespace Thin
open Site

/-- A same-level link through an exterior midpoint in layer l. -/
def Rail (A : Trace Site) (r i l x : Nat) : Prop :=
  A.Link (mark i x) (aux l (x+r)) (mark i (x+2*r))

/-- Given column parity p of the incoming level, take a link starting at
    s on the old level, one at t on the new, and join via columns u and v. -/
def Cross (r p s t u v : Nat) :=
  (p=1 ∧ s=0 ∧ t=1 ∧ u=r+1 ∧ v=r) ∨
  (p=0 ∧ s=2*r+1 ∧ t=2*r ∧ u=3*r+1 ∧ v=3*r)

theorem cross_exists (r : Nat) {p : Nat} (hp : p < 2) :
    ∃ s t u v, Cross r p s t u v := by
  by_cases h : p=1
  · exact ⟨0,1,r+1,r,.inl ⟨h,rfl,rfl,rfl,rfl⟩⟩
  exact ⟨2*r+1,2*r,3*r+1,3*r,.inr ⟨by omega,rfl,rfl,rfl,rfl⟩⟩

variable {r a b k s t u v p : Nat} {A B C : Trace Site}

/-- Consequences of inserting this level. No hypothesis on the absolute
    orientation of either cycle is needed. -/
structure Grown (r a b k s t : Nat) (A C : Trace Site) : Prop where
  size : C.n = A.n + (4*r+2)
  strip : Strip r a b (b+(4*r+2)) (k+1) C
  retain : ∀ {i x l y}, A.Edge (mark i x) (aux l y) → (l ≠ k-1 ∨ y ≠ b+s+r) →
    C.Edge (mark i x) (aux l y)
  fresh : ∀ x, x ≤ 2*r+(a+(k+1))%2 → x%2=(a+(k+1))%2 → x ≠ t →
    Rail C r (k+1) k (b+x)

def Crossing (r b k s t u v : Nat) (A B C : Trace Site) : Prop :=
  Trace.Weave A B C
    (mark k (b+s)) (aux (k-1) (b+s+r)) (mark k (b+s+2*r))
    (mark (k+1) (b+t)) (aux k (b+t+r)) (mark (k+1) (b+t+2*r))
    (aux k (b+u)) (aux k (b+v))

theorem join_level (hr : 3 ≤ r) (F : Strip r a b (b+(4*r+2)) k A)
    (L : Circle r b k p B) (X : Cross r p s t u v)
    (old : Rail A r k (k-1) (b+s)) : ∃ C, Crossing r b k s t u v A B C := by
  have dis : A.Apart B := by
    intro x i j
    have e := F.inside i
    have f := L.inside j
    cases x <;> simp only [Fits,InLevel] at e f <;> omega
  unfold Cross at X
  have new := L.links t (by omega) (by omega)
  have pos (j : Nat) (hj : j = u ∨ j = v) :
      (A.Has (aux k (b+j)) → aux k (b+j) = aux (k-1) (b+s+r)) ∧
      (B.Has (aux k (b+j)) → aux k (b+j) = aux k (b+t+r)) := by
    constructor
    · intro y
      have e := F.inside y
      simp only [Fits] at e
      omega
    intro y
    have e := L.inside y
    simp only [InLevel] at e
    exact congrArg (aux k) (by omega)
  exact Trace.weave dis old new
    (by rintro _ (rfl | rfl); exact pos u (.inl rfl); exact pos v (.inr rfl))
    (by intro e; have := (aux.inj e).2; omega)

theorem crossing_legal (F : Strip r a b (b+(4*r+2)) k A)
    (L : Circle r b k p B) (X : Cross r p s t u v)
    (S : Crossing r b k s t u v A B C) :
    ∀ ⦃x y⦄, C.Edge x y → Near r x y := by
  unfold Crossing at S
  unfold Cross at X
  apply S.legal near_symm F.legal L.legal <;> simp [Near,Reach] <;> omega

theorem crossing_strip (ha : a < 2) (hb : b%2 = 0) (hk : p = (a+(k+1))%2)
    (F : Strip r a b (b+(4*r+2)) k A) (L : Circle r b k p B)
    (X : Cross r p s t u v) (S : Crossing r b k s t u v A B C) :
    Strip r a b (b+(4*r+2)) (k+1) C := by
  refine ⟨?_,?_,crossing_legal F L X S⟩
  · intro x hx
    unfold Crossing at S
    unfold Cross at X
    rcases (S.mem x).1 hx with (⟨m,_⟩ | rfl) | (⟨m,_⟩ | rfl)
    · have j := F.inside m
      cases x <;> simp only [Fits] at j ⊢ <;> omega
    · simp only [Fits]; omega
    · have j := L.inside m
      cases x <;> simp only [Fits,InLevel] at j ⊢ <;> omega
    simp only [Fits]; omega
  intro i x h l w e
  unfold Crossing at S
  apply (S.mem _).2
  by_cases j : i ≤ k
  · exact .inl (.inl ⟨F.covers i x j l w e, by intro a; cases a⟩)
  have q : i = k+1 := by omega
  subst i
  exact .inr (.inl ⟨L.covers x l w (by omega), by intro a; cases a⟩)

theorem grow (hr : 3 ≤ r) (ha : a < 2) (hb : b%2=0)
    (F : Strip r a b (b+(4*r+2)) k A)
    (X : Cross r ((a+(k+1))%2) s t u v) (old : Rail A r k (k-1) (b+s)) :
    ∃ C, Grown r a b k s t A C := by
  have L := make_circle hr (Nat.mod_lt (a+(k+1)) (show 0<2 by decide)) b k
  obtain ⟨C,S⟩ := join_level hr F L X old
  have inside := crossing_strip ha hb rfl F L X S
  unfold Crossing at S
  refine ⟨C,⟨by rw [S.size,L.size],inside,?_,?_⟩⟩
  · intro i x l y edge away
    exact S.left edge (by intro e; cases e) (fun e => away.elim (fun p => p (aux.inj e).1) (fun p => p (aux.inj e).2))
  intro x xh xp xt
  have q := L.links x xh xp
  have ne : aux k (b+x+r) ≠ aux k (b+t+r) := by
    intro e
    have := (aux.inj e).2
    omega
  exact ⟨S.right q.1 (by intro e; cases e) ne,S.right q.2.1 (by intro e; cases e) ne,q.2.2⟩

end Thin
