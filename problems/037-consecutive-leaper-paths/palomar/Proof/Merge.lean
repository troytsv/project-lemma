/- Merge cycles by growing the set of marks in one distinguished component.
   The support may change, and the collection of configurations need not be finite. -/
module

public import Proof.Component

@[expose] public section

namespace Thin

variable {V S : Type}

private theorem Marker.saturate (M : V → Prop) (C : S → V → Prop) (z : V) (s₀ : S)
    (N : Nat) (limit : ∀ f : Nat → V, (∀ i, i < N → M (f i)) →
      ∃ i j, i < j ∧ j < N ∧ f i = f j)
    (advance : ∀ s, (¬ ∀ x, M x → C s x) →
      ∃ t c, M c ∧ ¬ C s c ∧ C t c ∧ ∀ x, M x → C s x → C t x) :
    ∃ s, ∀ x, M x → C s x := by
  apply Classical.byContradiction
  intro bad
  have many (k : Nat) : ∃ (s : S) (f : Nat → V),
      (∀ i, i < k → M (f i) ∧ C s (f i)) ∧
      (∀ i j, i < j → j < k → f i ≠ f j) := by
    induction k with
    | zero =>
      exact ⟨s₀,fun _ => z,fun _ hi => False.elim (by omega),
        fun _ _ _ hj => False.elim (by omega)⟩
    | succ k ih =>
      obtain ⟨s,f,hits,sep⟩ := ih
      obtain ⟨t,c,mc,nc,tc,keep⟩ := advance s (fun h => bad ⟨s,h⟩)
      let g (i : Nat) := if i = k then c else f i
      have stay (i : Nat) (h : i < k) : g i = f i := ite_eq_right (Nat.ne_of_lt h)
      have fresh : g k = c := ite_eq_left rfl
      refine ⟨t,g,?_,?_⟩
      · intro i hi
        by_cases eq : i = k
        · rw [eq,fresh]
          exact ⟨mc,tc⟩
        have ik : i < k := by omega
        rw [stay i ik]
        obtain ⟨mi,ci⟩ := hits i ik
        exact ⟨mi,keep _ mi ci⟩
      intro i j ij hj
      have ik : i < k := by omega
      rw [stay i ik]
      by_cases eq : j = k
      · rw [eq,fresh]
        intro hit
        exact nc (hit ▸ (hits i ik).2)
      rw [stay j (by omega)]
      exact sep i j ij (by omega)
  obtain ⟨_,f,hits,sep⟩ := many N
  obtain ⟨i,j,ij,hj,e⟩ := limit f (fun i h => (hits i h).1)
  exact sep i j ij hj e

/-- Each configuration consists of cycles on a variable support with fixed marks.
    A permitted switch between two differently labelled marks cuts out one
    auxiliary on each side and gives those marks a common neighbour. All old edges
    avoiding both discarded auxiliaries persist. The common neighbour can be
    reused from the cuts. -/
theorem merge_cycles [Nonempty S] (M : V → Prop) (D : S → V → Prop) (E : S → V → V → Prop)
    (start : ∃ x, M x)
    (small : ∃ N : Nat, ∀ f : Nat → V, (∀ i, i < N → ∃ s, D s (f i)) →
      ∃ i j, i < j ∧ j < N ∧ f i = f j)
    (marks : ∀ s x, M x → D s x)
    (touch : ∀ s x, D s x → M x ∨ ∃ y, M y ∧ E s x y)
    (rev : ∀ s ⦃x y⦄, E s x y → E s y x)
    (inside : ∀ s ⦃x y⦄, E s x y → D s x)
    (irr : ∀ s ⦃x⦄, ¬ E s x x)
    (degree : ∀ s ⦃x⦄, D s x → ∃ y z, y ≠ z ∧ ∀ u, E s x u ↔ u = y ∨ u = z)
    (switch : ∀ s (P : V → Prop), (∀ ⦃x y⦄, E s x y → (P x ↔ P y)) →
      (¬ ∀ ⦃x y⦄, M x → M y → (P x ↔ P y)) →
      ∃ t a b c d g, M a ∧ M c ∧ a ≠ c ∧ ¬ M b ∧ ¬ M d ∧ P a ∧ ¬ P c ∧
        E s a b ∧ E s c d ∧ E t a g ∧ E t c g ∧
        (∀ x y, E s x y → x ≠ b → y ≠ b → x ≠ d → y ≠ d → E t x y)) :
    ∃ s, ∀ P : V → Prop, (∀ ⦃x y⦄, E s x y → (P x ↔ P y)) →
      ∀ ⦃x y⦄, D s x → D s y → (P x ↔ P y) := by
  obtain ⟨s₀⟩ := (inferInstance : Nonempty S)
  obtain ⟨z,mz⟩ := start
  obtain ⟨N,pigeon⟩ := small
  let C (s : S) := Marker.InPart (E s) z
  have here (s : S) : C s z := fun _ _ => Iff.rfl
  have link (s : S) : ∀ ⦃x y⦄, E s x y → (C s x ↔ C s y) := Marker.along (E s) z
  have full : ∃ s, ∀ x, M x → C s x := by
    refine Marker.saturate M C z s₀ N ?_ ?_
    · intro f hf
      exact pigeon f (fun i hi => ⟨s₀,marks s₀ _ (hf i hi)⟩)
    intro s missing
    have diff : ¬ ∀ ⦃x y⦄, M x → M y → (C s x ↔ C s y) :=
      fun h => missing (fun x mx => (h mz mx).1 (here s))
    obtain ⟨t,a,b,c,d,g,ma,mc,_,nb,_,ca,nc,ab,cd,ag,cg,kept⟩ :=
      switch s (C s) (link s) diff
    have nd : ¬ C s d := fun u => nc ((link s cd).2 u)
    have ring := Marker.component_ring (D s) (E s) (marks s z mz)
      ⟨N,fun f hf => pigeon f (fun i hi => ⟨s,hf i hi⟩)⟩
      (rev s) (inside s) (irr s) (degree s)
    have transfer (x : V) (mx : M x) (cx : C s x) : C t x := by
      intro P hp
      have stable : ∀ ⦃u v⦄, C s u → E s u v → u ≠ b → v ≠ b → (P u ↔ P v) := by
        intro u v cu e ub vb
        have cv := (link s e).1 cu
        exact hp (kept u v e ub vb (fun eq => nd (eq ▸ cu)) (fun eq => nd (eq ▸ cv)))
      exact Marker.without_aux ring ca ab P stable (here s) cx
        (fun eq => nb (eq ▸ mz)) (fun eq => nb (eq ▸ mx))
    refine ⟨t,c,mc,nc,?_,transfer⟩
    intro P hp
    exact ((transfer a ma ca P hp).trans (hp ag)).trans (hp cg).symm
  obtain ⟨s,cover⟩ := full
  have reached {x : V} (hx : D s x) : C s x := by
    rcases touch s x hx with mx | ⟨y,my,e⟩
    · exact cover x mx
    exact (link s e).2 (cover y my)
  refine ⟨s,?_⟩
  intro P hp x y dx dy
  exact (reached dx P hp).symm.trans (reached dy P hp)

end Thin
