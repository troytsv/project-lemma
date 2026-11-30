import Mathlib.Combinatorics.SimpleGraph.Acyclic

namespace CoverForty.ExchangeForest

variable {α : Type*} [DecidableEq α]

/-- The simple graph whose unordered edges are the two-element supports in `E`. -/
def graph (E : Finset (Finset α)) : SimpleGraph α where
  Adj x y := x ≠ y ∧ {x, y} ∈ E
  symm := by
    constructor
    intro x y h
    exact ⟨h.1.symm, Finset.pair_comm x y ▸ h.2⟩
  loopless := by
    constructor
    intro x h
    exact h.1 rfl

@[simp] theorem graph_adj (E : Finset (Finset α)) (x y : α) :
    (graph E).Adj x y ↔ x ≠ y ∧ {x, y} ∈ E := Iff.rfl

theorem filter_card_le_edgeSet_ncard (E : Finset (Finset α))
    (pairs : ∀ e ∈ E, e.card = 2) (V : Finset α) :
    (E.filter (· ⊆ V)).card ≤ ((graph E).induce (V : Set α)).edgeSet.ncard := by
  classical
  let G := (graph E).induce (V : Set α)
  let f : G.edgeSet → ↥(E.filter (· ⊆ V)) := fun e =>
    ⟨(e.val.map Subtype.val).toFinset, by
      obtain ⟨z, hz⟩ := e
      induction z using Sym2.inductionOn with
      | _ x y =>
        have h : (graph E).Adj x.val y.val := hz
        rw [Sym2.map_mk, Sym2.toFinset_mk_eq, Finset.mem_filter]
        refine ⟨h.2, ?_⟩
        intro a ha
        simp only [Finset.mem_insert, Finset.mem_singleton] at ha
        rcases ha with rfl | rfl
        · exact x.property
        · exact y.property⟩
  have onto : Function.Surjective f := by
    rintro ⟨e, he⟩
    obtain ⟨he, sub⟩ := Finset.mem_filter.mp he
    obtain ⟨x, y, ne, rfl⟩ := Finset.card_eq_two.mp (pairs e he)
    let u : (V : Set α) := ⟨x, sub (by simp)⟩
    let v : (V : Set α) := ⟨y, sub (by simp)⟩
    have edge : s(u, v) ∈ G.edgeSet := ⟨ne, he⟩
    refine ⟨⟨s(u, v), edge⟩, Subtype.ext ?_⟩
    simp [f, u, v, Sym2.toFinset_mk_eq]
  let := Fintype.ofFinite G.edgeSet
  have h := Fintype.card_le_of_surjective f onto
  simpa only [G, Set.fintypeCard_eq_ncard, Fintype.card_coe] using h

/-- A forest satisfies the sparsity bound on every finite vertex set. -/
theorem sparse_of_acyclic (E : Finset (Finset α))
    (pairs : ∀ e ∈ E, e.card = 2) (forest : (graph E).IsAcyclic)
    (V : Finset α) : (E.filter (· ⊆ V)).card ≤ V.card - 1 := by
  classical
  by_cases empty : V = ∅
  · subst V
    have h : (E.filter (· ⊆ (∅ : Finset α))) = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro e he
      obtain ⟨he, sub⟩ := Finset.mem_filter.mp he
      have := Finset.card_le_card sub
      simp [pairs e he] at this
    rw [h, Finset.card_empty]
    exact Nat.zero_le _
  · obtain ⟨v, hv⟩ := Finset.nonempty_iff_ne_empty.mpr empty
    let _ : Nonempty ↥(V : Set α) := ⟨⟨v, hv⟩⟩
    have h := (forest.induce (V : Set α)).ncard_edgeSet_add_one_le_card
    have hcard : Nat.card ↥(V : Set α) = V.card := by
      rw [Nat.card_eq_fintype_card]
      exact Fintype.card_coe V
    rw [hcard] at h
    have := filter_card_le_edgeSet_ncard E pairs V
    omega

/-- A violation of sparsity supplies a cycle in the induced exchange graph. -/
theorem cycle_of_not_sparse (E : Finset (Finset α))
    (pairs : ∀ e ∈ E, e.card = 2) (V : Finset α)
    (excess : V.card - 1 < (E.filter (· ⊆ V)).card) :
    ∃ (v : (V : Set α)) (c : ((graph E).induce (V : Set α)).Walk v v), c.IsCycle := by
  classical
  by_cases empty : V = ∅
  · subst V
    have pos : 0 < (E.filter (· ⊆ (∅ : Finset α))).card := by
      simpa only [Finset.card_empty, Nat.zero_sub] using excess
    obtain ⟨e, he⟩ := Finset.card_pos.mp pos
    obtain ⟨he, sub⟩ := Finset.mem_filter.mp he
    have := Finset.card_le_card sub
    simp [pairs e he] at this
  · obtain ⟨v, hv⟩ := Finset.nonempty_iff_ne_empty.mpr empty
    let _ : Nonempty ↥(V : Set α) := ⟨⟨v, hv⟩⟩
    apply SimpleGraph.exists_isCycle_of_card_le
    have hcard : Nat.card ↥(V : Set α) = V.card := by
      rw [Nat.card_eq_fintype_card]
      exact Fintype.card_coe V
    rw [hcard]
    have := filter_card_le_edgeSet_ncard E pairs V
    omega

/-- A violation of sparsity also supplies two distinct simple paths with common endpoints. -/
theorem paths_of_not_sparse (E : Finset (Finset α))
    (pairs : ∀ e ∈ E, e.card = 2) (V : Finset α)
    (excess : V.card - 1 < (E.filter (· ⊆ V)).card) :
    ∃ (v w : (V : Set α)) (p q : ((graph E).induce (V : Set α)).Path v w), p ≠ q := by
  classical
  by_contra! equal
  have acyclic : ((graph E).induce (V : Set α)).IsAcyclic :=
    SimpleGraph.isAcyclic_iff_subsingleton_path.mpr fun v w => ⟨equal v w⟩
  obtain ⟨v, c, hc⟩ := cycle_of_not_sparse E pairs V excess
  exact acyclic c hc

omit [DecidableEq α] in
/-- The two sums of endpoint weights differ only at the endpoints of a walk. -/
theorem walk_darts_balance {G : SimpleGraph α} {u v : α}
    (p : G.Walk u v) (weight : α → ℕ) :
    (p.darts.map (fun d => weight d.fst)).sum + weight v =
      (p.darts.map (fun d => weight d.snd)).sum + weight u := by
  induction p with
  | nil => rfl
  | cons h p ih =>
    simp only [SimpleGraph.Walk.darts_cons, List.map_cons, List.sum_cons]
    omega

omit [DecidableEq α] in
/-- Every closed walk has the same total weight at its darts' starts and ends. -/
theorem closed_walk_darts_balance {G : SimpleGraph α} {u : α}
    (p : G.Walk u u) (weight : α → ℕ) :
    (p.darts.map (fun d => weight d.fst)).sum =
      (p.darts.map (fun d => weight d.snd)).sum :=
  Nat.add_right_cancel (walk_darts_balance p weight)

end CoverForty.ExchangeForest
