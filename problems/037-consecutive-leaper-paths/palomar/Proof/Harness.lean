module

public import Proof.Merge
public import Proof.Tally

@[expose] public section

namespace Thin.Fold

abbrev Wire := Dot → Dot → Prop
abbrev Place := Sum Dot Dot

def Mark (A : Dot → Prop) : Place → Prop
  | .inl p => A p
  | .inr _ => False

def Node (A : Dot → Prop) (F : Wire) : Place → Prop
  | .inl p => A p
  | .inr y => ∃ p, F p y

def Step (F : Wire) : Place → Place → Prop
  | .inl p, .inr q | .inr q, .inl p => F p q
  | _, _ => False

structure Regular (A : Dot → Prop) (F : Wire) : Prop where
  left : ∀ ⦃p q⦄, F p q → A p
  pts : ∀ p, A p → Tally (F p) 2
  via : ∀ ⦃p q⦄, F p q → Tally (fun x => F x q) 2

def Holds (F : Wire) (P : Dot → Prop) :=
  ∀ ⦃x y z⦄, F x z → F y z → (P x ↔ P y)

/-- Across different components, two assignments can exchange just the
    two specified links. Only one new shared neighbour has to be exhibited. -/
def Switch (F G : Wire) (u v : Dot) : Prop :=
  ∃ b d g, F u b ∧ F v d ∧ G u g ∧ G v g ∧
    ∀ ⦃x y⦄, F x y → y≠b → y≠d → G x y

def Joined {S : Type} (A : Dot → Prop) (L : S → Wire) :=
  ∀ s P, Holds (L s) P →
    (∀ t u v, Switch (L s) (L t) u v → (P u ↔ P v)) →
    ∀ x y, A x → A y → (P x ↔ P y)

def Bounded (D : Place → Prop) := ∃ N : Nat, ∀ f : Nat → Place,
  (∀ i, i<N → D (f i)) → ∃ i j, i<j ∧ j<N ∧ f i = f j

namespace Regular
variable {A : Dot → Prop} {F : Wire}

theorem symmetric (F : Wire) ⦃x y⦄ (h : Step F x y) : Step F y x := by
  cases x <;> cases y <;> exact h

theorem support (r : Regular A F) ⦃x y⦄ (h : Step F x y) : Node A F x := by
  cases x <;> cases y
  · exact False.elim h
  · exact r.left h
  · exact ⟨_,h⟩
  exact False.elim h

theorem degree (r : Regular A F) ⦃x⦄ (h : Node A F x) :
    ∃ y z, y≠z ∧ ∀ u, Step F x u ↔ u=y ∨ u=z := by
  cases x with
  | inl p =>
    obtain ⟨v,w,n,e⟩ := (r.pts p h).pair
    refine ⟨.inr v,.inr w,fun a => n (Sum.inr.inj a),?_⟩
    rintro (q|q) <;> simp [Step,e]
  | inr p =>
    obtain ⟨q,hq⟩ := h
    obtain ⟨v,w,n,e⟩ := (r.via hq).pair
    refine ⟨.inl v,.inl w,fun a => n (Sum.inl.inj a),?_⟩
    rintro (u|u) <;> simp [Step,e]

end Regular

theorem assemble {S : Type} [Nonempty S] {A : Dot → Prop} {L : S → Wire}
    (start : ∃ x, A x)
    (small : Bounded (fun x => ∃ s, Node A (L s) x))
    (reg : ∀ s, Regular A (L s)) (conn : Joined A L) :
    ∃ s, ∃ T : Trace Place, (∀ x, T.Has x ↔ Node A (L s) x) ∧
      ∀ x y, T.Edge x y ↔ Step (L s) x y := by
  obtain ⟨v,hv⟩ := start
  have marks (s : S) (x : Place) : Mark A x → Node A (L s) x := by
    cases x
    · exact id
    exact False.elim
  have touch (s : S) (x : Place) (h : Node A (L s) x) :
      Mark A x ∨ ∃ y, Mark A y ∧ Step (L s) x y := by
    cases x with
    | inl p => exact .inl h
    | inr q =>
      obtain ⟨p,e⟩ := h
      exact .inr ⟨.inl p,(reg s).left e,e⟩
  have irr (s : S) ⦃x⦄ : ¬ Step (L s) x x := by cases x <;> exact id
  obtain ⟨s,w⟩ := merge_cycles (Mark A) (fun s => Node A (L s)) (fun s => Step (L s))
    ⟨.inl v,hv⟩ small marks touch (fun s _ _ e => Regular.symmetric _ e)
    (fun s _ _ e => (reg s).support e) (fun s _ h => irr s h) (fun s _ h => (reg s).degree h) (by
      intro s P step spread
      apply Classical.byContradiction
      intro stuck
      apply spread
      have pins : Holds (L s) (fun x => P (.inl x)) := by
        intro x y z h k
        exact (step (x:=.inl x) (y:=.inr z) h).trans (step (x:=.inr z) (y:=.inl y) k)
      have cross (t : S) (u v b d g : Dot) (hu : L s u b) (hv : L s v d)
          (tu : L t u g) (tv : L t v g)
          (keep : ∀ ⦃x y⦄, L s x y → y≠b → y≠d → L t x y)
          (p : P (.inl u)) : P (.inl v) := by
        apply Classical.byContradiction
        intro n
        apply stuck
        refine ⟨t,.inl u,.inr b,.inl v,.inr d,.inr g,(reg s).left hu,(reg s).left hv,
          fun e => n (e ▸ p),id,id,p,n,hu,hv,tu,tv,?_⟩
        rintro (x|x) (y|y) e a f c h
        · exact False.elim e
        · exact keep e (fun l => f (congrArg Sum.inr l)) (fun l => h (congrArg Sum.inr l))
        · exact keep e (fun l => a (congrArg Sum.inr l)) (fun l => c (congrArg Sum.inr l))
        exact False.elim e
      have same := conn s _ pins (by
        rintro t u v ⟨b,d,g,hu,hv,tu,tv,h⟩
        exact ⟨cross t u v b d g hu hv tu tv h,
          cross t v u d b g hv hu tv tu (fun _ _ e a b => h e b a)⟩)
      rintro (x|x) (y|y) a b
      · exact same x y a b
      · exact False.elim b
      · exact False.elim a
      exact False.elim a)
  obtain ⟨N,pig⟩ := small
  obtain ⟨T,_,a,b⟩ := ordered_ring (Node A (L s)) (Step (L s)) ⟨.inl v,hv⟩
    ⟨N,fun f h => pig f (fun i hi => ⟨s,h i hi⟩)⟩ (fun _ _ h => Regular.symmetric _ h)
    (fun _ _ h => (reg s).support h) (fun _ h => irr s h) (fun _ h => (reg s).degree h) w
  exact ⟨s,T,a,b⟩

end Thin.Fold
