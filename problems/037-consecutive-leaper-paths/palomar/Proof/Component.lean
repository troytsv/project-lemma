/- A predicate constant along every edge is constant on a connected component.
   In a finite simple graph of degree two, removing one vertex of a component
   still leaves a connected path. -/
module

public import Proof.Order
public import Proof.Segments

@[expose] public section

namespace Thin.Marker

variable {V : Type}

def InPart (E : V → V → Prop) (z x : V) : Prop :=
  ∀ P : V → Prop, (∀ ⦃u v⦄, E u v → (P u ↔ P v)) → (P z ↔ P x)

theorem along (E : V → V → Prop) (z : V) :
    ∀ ⦃x y⦄, E x y → (InPart E z x ↔ InPart E z y) := by
  intro x y e
  constructor
  · intro hx P h
    exact (hx P h).trans (h e)
  intro hy P h
  exact (hy P h).trans (h e).symm

theorem component_ring (D : V → Prop) (E : V → V → Prop) {z : V} (hz : D z)
    (small : ∃ N : Nat, ∀ f : Nat → V, (∀ i, i < N → D (f i)) →
      ∃ i j, i < j ∧ j < N ∧ f i = f j)
    (rev : ∀ ⦃x y⦄, E x y → E y x)
    (inside : ∀ ⦃x y⦄, E x y → D x)
    (irr : ∀ ⦃x⦄, ¬ E x x)
    (degree : ∀ ⦃x⦄, D x → ∃ y w, y ≠ w ∧ ∀ u, E x u ↔ u = y ∨ u = w) :
    ∃ A : Trace V, 3 ≤ A.n ∧ (∀ x, A.Has x ↔ InPart E z x) ∧
      (∀ x y, A.Edge x y ↔ InPart E z x ∧ E x y) := by
  let C := InPart E z
  have here : C z := fun _ _ => Iff.rfl
  have sub {x : V} (cx : C x) : D x := by
    have hd : ∀ ⦃u v⦄, E u v → (D u ↔ D v) := by
      intro u v e
      exact ⟨fun _ => inside (rev e),fun _ => inside e⟩
    exact (cx D hd).1 hz
  have link : ∀ ⦃x y⦄, E x y → (C x ↔ C y) := along E z
  have conn (P : V → Prop) (hp : ∀ ⦃x y⦄, C x ∧ E x y → (P x ↔ P y)) :
      ∀ ⦃x y⦄, C x → C y → (P x ↔ P y) := by
    let Q (x : V) := C x ∧ P x
    have good : ∀ ⦃x y⦄, E x y → (Q x ↔ Q y) := by
      intro x y e
      constructor
      · intro h
        exact ⟨(link e).1 h.1,(hp ⟨h.1,e⟩).1 h.2⟩
      intro h
      have cx := (link e).2 h.1
      exact ⟨cx,(hp ⟨cx,e⟩).2 h.2⟩
    have read {x : V} (cx : C x) : P z ↔ P x := by
      have h := cx Q good
      exact ⟨fun p => (h.1 ⟨here,p⟩).2,fun p => (h.2 ⟨cx,p⟩).2⟩
    intro x y cx cy
    exact (read cx).symm.trans (read cy)
  refine ordered_ring C (fun x y => C x ∧ E x y) ⟨z,here⟩ ?_ ?_ ?_ ?_ ?_ conn
  · obtain ⟨N,h⟩ := small
    exact ⟨N,fun f hf => h f (fun i hi => sub (hf i hi))⟩
  · intro x y e
    exact ⟨(link e.2).1 e.1,rev e.2⟩
  · intro x y e
    exact e.1
  · intro x e
    exact irr e.2
  intro x cx
  obtain ⟨y,w,ne,h⟩ := degree (sub cx)
  exact ⟨y,w,ne,fun u => ⟨fun p => (h u).1 p.2,fun p => ⟨cx,(h u).2 p⟩⟩⟩

private theorem linear (A : Trace V) (P : V → Prop)
    (stable : ∀ ⦃x y⦄, A.Step x y → (P x ↔ P y)) :
    ∀ ⦃x y⦄, A.Has x → A.Has y → (P x ↔ P y) := by
  have read (i : Nat) (hi : i < A.n) : P (A.f 0) ↔ P (A.f i) := by
    induction i with
    | zero => exact Iff.rfl
    | succ i ih =>
      have li : i < A.n := by omega
      exact (ih li).trans (stable ⟨i,i+1,li,hi,.inl rfl,rfl,rfl⟩)
  rintro x y ⟨i,hi,rfl⟩ ⟨j,hj,rfl⟩
  exact (read i hi).symm.trans (read j hj)

/-- Cut a component at the edge from a to b and discard b.
    Stability on the remaining edges suffices for the entire remainder. -/
theorem without_aux {E : V → V → Prop} {z a b : V}
    (ring : ∃ A : Trace V, 3 ≤ A.n ∧ (∀ x, A.Has x ↔ InPart E z x) ∧
      (∀ x y, A.Edge x y ↔ InPart E z x ∧ E x y))
    (ha : InPart E z a) (ab : E a b) (P : V → Prop)
    (stable : ∀ ⦃x y⦄, InPart E z x → E x y → x ≠ b → y ≠ b → (P x ↔ P y)) :
    ∀ ⦃x y⦄, InPart E z x → InPart E z y → x ≠ b → y ≠ b → (P x ↔ P y) := by
  obtain ⟨A,long,mem,edge⟩ := ring
  obtain ⟨B,n,_,last,keep,adj⟩ := Trace.cut ((edge a b).2 ⟨ha,ab⟩)
  have h : 1 < B.n := by omega
  have rest (x : V) : (B.trim h).Has x ↔ InPart E z x ∧ x ≠ b := by
    rw [Trace.trim_has,last,keep,mem]
  have step : ∀ ⦃x y⦄, (B.trim h).Step x y → (P x ↔ P y) := by
    intro x y e
    rw [Trace.trim_step,last] at e
    obtain ⟨cx,f⟩ := (edge x y).1 ((adj x y).1 e.1.edge)
    exact stable cx f e.2.1 e.2.2
  intro x y cx cy xb yb
  exact linear (B.trim h) P step ((rest x).2 ⟨cx,xb⟩) ((rest y).2 ⟨cy,yb⟩)

end Thin.Marker
