module

public import Proof.Segments

@[expose] public section

namespace Thin

theorem Ends.use {V : Type} {x y u v : V} {R : V → V → Prop}
    (e : Ends x y u v) (sym : ∀ ⦃a b⦄, R a b → R b a) (h : R x y) : R u v := by
  rcases e with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact h
  exact sym h

namespace Trace

variable {V : Type} {A B C : Trace V} {a b c d u v e f g h : V}

theorem step_of_large (n : 3 ≤ A.n) : A.Step u v ↔ A.Edge u v ∧ ¬ Ends A.first A.last u v := by
  constructor
  · intro s
    refine ⟨s.edge,?_⟩
    obtain ⟨i,j,hi,hj,d,rfl,rfl⟩ := s
    unfold Beside at d
    have p : A.n - 1 < A.n := by omega
    rintro (⟨h,k⟩ | ⟨h,k⟩)
    · have := A.unique hi A.pos h
      have := A.unique hj p k
      omega
    · have := A.unique hi p h
      have := A.unique hj A.pos k
      omega
  exact fun s => s.1.split.resolve_right s.2

/-- Switch two edges between disjoint cycles. The cyclic incidence equivalence
    records every retained edge, not only the four affected degrees. -/
structure Swap (A B C : Trace V) (a b c d : V) : Prop where
  size : C.n = A.n + B.n
  mem : ∀ x, C.Has x ↔ A.Has x ∨ B.Has x
  edges : ∀ x y, C.Edge x y ↔ (A.Edge x y ∧ ¬ Ends a b x y) ∨
    (B.Edge x y ∧ ¬ Ends c d x y) ∨ Ends b c x y ∨ Ends a d x y

theorem switch (na : 3 ≤ A.n) (nb : 3 ≤ B.n) (dis : A.Apart B)
    (left : A.Edge a b) (right : B.Edge c d) : ∃ C, Swap A B C a b c d := by
  obtain ⟨P,np,pa,pb,pm,pe⟩ := cut left
  obtain ⟨Q,nq,qc,qd,qm,qe⟩ := cut right
  have apart : P.Apart Q := fun x i j => dis ((pm x).1 i) ((qm x).1 j)
  refine ⟨P.cat Q apart,by
    constructor
    · change P.n + Q.n = _
      rw [np,nq]
    · intro x
      rw [cat_has,pm,qm]
    intro x y
    rw [cat_edge,step_of_large (by omega),step_of_large (by omega),pe,qe,pa,pb,qc,qd]⟩

theorem Swap.first (s : Swap A B C a b c d) : C.Edge a d :=
  (s.edges a d).2 (.inr (.inr (.inr (.inl ⟨rfl,rfl⟩))))

theorem Swap.second (s : Swap A B C a b c d) : C.Edge b c :=
  (s.edges b c).2 (.inr (.inr (.inl (.inl ⟨rfl,rfl⟩))))

theorem Swap.left (s : Swap A B C a b c d) (p : A.Edge u v) (q : ¬ Ends a b u v) :
    C.Edge u v := (s.edges u v).2 (.inl ⟨p,q⟩)

theorem Swap.right (s : Swap A B C a b c d) (p : B.Edge u v) (q : ¬ Ends c d u v) :
    C.Edge u v := (s.edges u v).2 (.inr (.inl ⟨p,q⟩))

theorem Swap.legal (s : Swap A B C a b c d) {R : V → V → Prop}
    (sym : ∀ ⦃x y⦄, R x y → R y x)
    (pa : ∀ ⦃x y⦄, A.Edge x y → R x y) (pb : ∀ ⦃x y⦄, B.Edge x y → R x y)
    (ad : R a d) (bc : R b c) : ∀ ⦃x y⦄, C.Edge x y → R x y := by
  intro x y h
  rcases (s.edges x y).1 h with p | p | p | p
  · exact pa p.1
  · exact pb p.1
  · exact p.use sym bc
  exact p.use sym ad

def Link (A : Trace V) (a e b : V) := A.Edge a e ∧ A.Edge b e ∧ a ≠ b

/-- Remove two auxiliary vertices e, f and reconnect the two paths using g, h.
    A new auxiliary may be one of the discarded vertices. -/
structure Weave (A B C : Trace V) (a e b c f d g h : V) : Prop where
  size : C.n = A.n + B.n
  mem : ∀ x, C.Has x ↔ ((A.Has x ∧ x ≠ e) ∨ x = h) ∨ ((B.Has x ∧ x ≠ f) ∨ x = g)
  edges : ∀ x y, C.Edge x y ↔
    ((A.Edge x y ∧ x ≠ e ∧ y ≠ e) ∨ Ends b h x y) ∨
    ((B.Edge x y ∧ x ≠ f ∧ y ≠ f) ∨ Ends c g x y) ∨
    Ends h d x y ∨ Ends a g x y

theorem weave (dis : A.Apart B) (l : A.Link a e b) (r : B.Link c f d)
    (fresh : ∀ x, x = g ∨ x = h → (A.Has x → x = e) ∧ (B.Has x → x = f)) (ne : g ≠ h) :
    ∃ C, Weave A B C a e b c f d g h := by
  obtain ⟨P,np,pa,pb,pm,pe⟩ := peel l.1 l.2.1 l.2.2
  obtain ⟨Q,nq,qd,qc,qm,qe⟩ := peel r.2.1 r.1 (Ne.symm r.2.2)
  have p : P.Apart (one h) := by
    intro x xP xh
    obtain ⟨p,t⟩ := (pm x).1 xP
    exact t ((fresh x (.inr (one_has.1 xh))).1 p)
  have q : Q.Apart (one g) := by
    intro x xQ xg
    obtain ⟨q,t⟩ := (qm x).1 xQ
    exact t ((fresh x (.inl (one_has.1 xg))).2 q)
  have both : (P.cat (one h) p).Apart (Q.cat (one g) q) := by
    intro x xp xq
    rw [cat_has,one_has,pm] at xp
    rw [cat_has,one_has,qm] at xq
    rcases xp with ⟨i,t⟩ | j <;> rcases xq with ⟨k,w⟩ | z
    · exact dis i k
    · exact t ((fresh x (.inl z)).1 i)
    · exact w ((fresh x (.inr j)).2 k)
    exact ne (z.symm.trans j)
  refine ⟨_,show Weave A B ((P.cat (one h) p).cat _ both) a e b c f d g h from ?_⟩
  constructor
  · change P.n + 1 + (Q.n + 1) = _
    rw [np,nq]
  · intro x
    rw [cat_has,cat_has,cat_has,pm,qm,one_has,one_has]
  intro x y
  simp only [cat_edge,cat_step,cat_first,cat_last,one_no_step, false_or,
    pe,qe,pa,pb,qd,qc]
  rfl

theorem Weave.legal (s : Weave A B C a e b c f d g h) {R : V → V → Prop}
    (sym : ∀ ⦃x y⦄, R x y → R y x)
    (pa : ∀ ⦃x y⦄, A.Edge x y → R x y) (pb : ∀ ⦃x y⦄, B.Edge x y → R x y)
    (ag : R a g) (cg : R c g) (bh : R b h) (dh : R d h) : ∀ ⦃x y⦄, C.Edge x y → R x y := by
  intro x y k
  rcases (s.edges x y).1 k with (p | p) | (p | p) | p | p
  · exact pa p.1
  · exact p.use sym bh
  · exact pb p.1
  · exact p.use sym cg
  · exact p.use sym (sym dh)
  exact p.use sym ag

theorem Weave.left (s : Weave A B C a e b c f d g h)
    (p : A.Edge u v) (u' : u ≠ e) (v' : v ≠ e) : C.Edge u v :=
  (s.edges u v).2 (.inl (.inl ⟨p,u',v'⟩))

theorem Weave.right (s : Weave A B C a e b c f d g h)
    (p : B.Edge u v) (u' : u ≠ f) (v' : v ≠ f) : C.Edge u v :=
  (s.edges u v).2 (.inr (.inl (.inl ⟨p,u',v'⟩)))

end Trace
end Thin
