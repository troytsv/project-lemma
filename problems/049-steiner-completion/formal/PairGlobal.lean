import PairSingle

/-!
At exactly t units, the only new tests are two-unit links of strength two.
A restriction keeps full sets of labels, including the new anchor.
-/

namespace SimpleLeave

open Finset

universe u

variable {α : Type u} [DecidableEq α] {V A I T : Finset α}
  {k t m i : ℕ} {E C : Family α}

namespace PairGlobal

/-- At strength two the current anchor itself must pass the test. -/
private theorem base (ha : A ⊆ V) (he : E ⊆ faces V A 2)
    (mass : E.card = 2 * k.choose 2) (p : Tests V A k 2 E) :
    ∃ C, Solves V A k 2 2 E C := by
  have hi : A ∈ faces V A (2 - 2) := mem_faces.mpr ⟨ha, Subset.rfl, by simp⟩
  have same : E.filter (fun T => A ⊆ T) = E := by
    ext T
    rw [mem_filter]
    exact ⟨fun h => h.1, fun h => ⟨h, (mem_faces.mp (he h)).2.1⟩⟩
  have two : load E A = 2 * (k - (2 - 2)).choose 2 := by
    unfold load
    rw [same]
    exact mass
  obtain ⟨C, s⟩ := p A hi two
  rw [same] at s
  exact ⟨C, s⟩

/-- If there is a critical point, choose just one. Otherwise every
light point has a short enough list for direct assembly. -/
theorem sufficient (V : Finset α) (t : ℕ) :
    ∀ (A : Finset α) (k : ℕ) (E : Family α), A ⊆ V → 2 ≤ t → t < k →
    E ⊆ faces V A t → E.card = t * k.choose t → Checks V A k t (t - 1) E →
    Tests V A k t E → ∃ C, Solves V A k t t E C := by
  induction t with
  | zero =>
    intro _ _ _ _ ht
    omega
  | succ t ih =>
    intro A k E ha ht hk he mass checks tests
    by_cases one : t = 1
    · subst t
      exact base ha he mass tests
    have two : 2 ≤ t := by omega
    obtain ⟨s, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show k ≠ 0 by omega)
    by_cases crit : ∃ x ∈ V \ A, (star E x).card = t * s.choose t
    · obtain ⟨x, hx, deg⟩ := crit
      obtain ⟨hxV, hxA⟩ := mem_sdiff.mp hx
      have sub : insert x A ⊆ V := insert_subset_iff.mpr ⟨hxV, ha⟩
      have link : star E x ⊆ faces V (insert x A) t := by
        intro T hT
        obtain ⟨hin, hxt⟩ := mem_filter.mp hT
        exact (next_face hxA).mpr ⟨he hin, hxt⟩
      obtain ⟨X, sol⟩ := ih (insert x A) s (star E x) sub two (by omega) link deg
        (checks.child (d := t - 1) hxA (by omega)) (tests.child two hxA)
      have uniq : ∃! Y, Solves V (insert x A) s t t (star E x) Y :=
        ⟨X, sol, fun _ h => unique (by omega) (le_refl _) h sol⟩
      exact ((single_descent ha (by omega) hk he mass checks hx deg).mpr uniq).exists
    · exact (no_critical ha ht hk he mass checks (fun x hx h => crit ⟨x, hx, h⟩)).exists

end PairGlobal

/-- Exact boundary criterion with any fixed set of labels. -/
theorem boundary_anchored_iff (ha : A ⊆ V) (ht : 2 ≤ t) (hk : t < k)
    (he : E ⊆ faces V A t) (mass : E.card = t * k.choose t)
    (checks : Checks V A k t (t - 1) E) :
    (∃! C, Solves V A k t t E C) ↔
      ∀ I ∈ faces V A (t - 2), load E I = 2 * (k - (t - 2)).choose 2 →
        ∃ F, Solves V I (k - (t - 2)) 2 2 (E.filter (fun T => I ⊆ T)) F := by
  constructor
  · rintro ⟨C, s, _⟩
    exact PairGlobal.necessary ht hk he s
  · intro tests
    obtain ⟨C, s⟩ := PairGlobal.sufficient V t A k E ha ht hk he mass checks tests
    exact ⟨C, s, fun _ h => unique hk.le (le_refl t) h s⟩

namespace PairGlobal

private theorem no_anchor :
    T ∈ faces V ∅ t ↔ T ⊆ V ∧ T.card = t := by
  simp [mem_faces]

private theorem plain_iff :
    Solves V ∅ k t t E C ↔
      C.card = t ∧ (∀ B ∈ C, B ⊆ V ∧ B.card = k) ∧
      ∀ T : Finset α, T ⊆ V → T.card = t →
        (C.filter (fun B => T ⊆ B)).card = if T ∈ E then 1 else 0 := by
  constructor
  · intro s
    exact ⟨s.size, fun B hB => no_anchor.mp (s.blocks hB),
      fun T sub size => s.rows T (no_anchor.mpr ⟨sub, size⟩)⟩
  · rintro ⟨size, blocks, hits⟩
    refine ⟨fun B hB => no_anchor.mpr (blocks B hB), size, ?_⟩
    intro T hT
    obtain ⟨sub, card⟩ := no_anchor.mp hT
    exact hits T sub card

private theorem with_anchor (inc : ∀ B ∈ C, I ⊆ B) (J : Finset α) :
    load C (I ∪ J) = load C J := by
  unfold load
  apply congrArg Finset.card
  ext B
  simp only [mem_filter, union_subset_iff]
  exact ⟨fun h => ⟨h.1, h.2.2⟩, fun h => ⟨h.1, inc B h.1, h.2⟩⟩

/-- The two cliques are recorded as full k-sets containing I. A pair J
outside I lies in just as many of them as the full row I ∪ J does. -/
theorem link_iff (ht : 2 ≤ t) (hk : t < k) (hi : I ⊆ V) (ci : I.card = t - 2) :
    Solves V I (k - (t - 2)) 2 2 (E.filter (fun T => I ⊆ T)) C ↔
      C.card = 2 ∧ (∀ B ∈ C, B ⊆ V ∧ I ⊆ B ∧ B.card = k) ∧
      ∀ J : Finset α, J ⊆ V \ I → J.card = 2 →
        (C.filter (fun B => J ⊆ B)).card = if I ∪ J ∈ E then 1 else 0 := by
  have width : ∀ B : Finset α,
      B ∈ faces V I (k - (t - 2)) ↔ B ⊆ V ∧ I ⊆ B ∧ B.card = k := by
    intro B
    rw [mem_faces, show I.card + (k - (t - 2)) = k by omega]
  have test : ∀ T : Finset α, I ⊆ T →
      (if T ∈ E.filter (fun U => I ⊆ U) then 1 else 0 : ℕ) =
      (if T ∈ E then 1 else 0) := by
    intro T sub
    simp only [mem_filter, sub, and_true]
  constructor
  · intro s
    refine ⟨s.size, fun B hB => (width B).mp (s.blocks hB), ?_⟩
    intro J hj cj
    have hv : J ⊆ V := fun _ h => (mem_sdiff.mp (hj h)).1
    have dis : Disjoint I J := disjoint_left.mpr (fun _ h h' => (mem_sdiff.mp (hj h')).2 h)
    have row : I ∪ J ∈ faces V I 2 := mem_faces.mpr
      ⟨union_subset hi hv, subset_union_left, by rw [card_union_of_disjoint dis, cj]⟩
    have inc : ∀ B ∈ C, I ⊆ B := fun _ h => (mem_faces.mp (s.blocks h)).2.1
    have hit := s.rows (I ∪ J) row
    rw [with_anchor inc J, test (I ∪ J) subset_union_left] at hit
    exact hit
  · rintro ⟨size, blocks, hits⟩
    refine ⟨fun B hB => (width B).mpr (blocks B hB), size, ?_⟩
    intro T hT
    obtain ⟨hv, sub, ct⟩ := mem_faces.mp hT
    have keep : T \ I ⊆ V \ I := by
      intro x hx
      obtain ⟨h, hn⟩ := mem_sdiff.mp hx
      exact mem_sdiff.mpr ⟨hv h, hn⟩
    have two : (T \ I).card = 2 := by
      rw [card_sdiff_of_subset sub, ct, Nat.add_sub_cancel_left]
    have un : I ∪ (T \ I) = T := by rw [union_comm, sdiff_union_of_subset sub]
    have inc : ∀ B ∈ C, I ⊆ B := fun B h => (blocks B h).2.1
    have eq := with_anchor inc (T \ I)
    have hit := hits _ keep two
    rw [un] at eq hit
    rw [eq, test T sub]
    exact hit

end PairGlobal

/-- The t-unit boundary on the given labels. The graph test counts each
edge exactly once and each nonedge zero times. It permits isolated labels
and the two cliques may have a common vertex. -/
theorem boundary_iff (V : Finset α) (t k : ℕ) (E : Finset (Finset α))
    (ht : 2 ≤ t) (hk : t < k)
    (rows : ∀ T ∈ E, T ⊆ V ∧ T.card = t)
    (mass : E.card = t * k.choose t)
    (check : ∀ I : Finset α, I ⊆ V → 1 ≤ I.card → I.card < t →
      (k - I.card).choose (t - I.card) ∣ (E.filter (fun T => I ⊆ T)).card) :
    (∃! C : Finset (Finset α), C.card = t ∧ (∀ B ∈ C, B ⊆ V ∧ B.card = k) ∧
      ∀ T : Finset α, T ⊆ V → T.card = t →
        (C.filter (fun B => T ⊆ B)).card = if T ∈ E then 1 else 0) ↔
    ∀ I : Finset α, I ⊆ V → I.card = t - 2 →
      (E.filter (fun T => I ⊆ T)).card = 2 * (k - (t - 2)).choose 2 →
      ∃ F : Finset (Finset α), F.card = 2 ∧ (∀ B ∈ F, B ⊆ V ∧ I ⊆ B ∧ B.card = k) ∧
        ∀ J : Finset α, J ⊆ V \ I → J.card = 2 →
          (F.filter (fun B => J ⊆ B)).card = if I ∪ J ∈ E then 1 else 0 := by
  have he : E ⊆ faces V ∅ t := fun T hT => PairGlobal.no_anchor.mpr (rows T hT)
  have divs : Checks V ∅ k t (t - 1) E := by
    intro i lo hi I hI
    obtain ⟨sub, card⟩ := PairGlobal.no_anchor.mp hI
    subst i
    exact check I sub lo (by omega)
  constructor
  · rintro ⟨C, h, _⟩ I hi ci two
    have s : Solves V ∅ k t t E C := PairGlobal.plain_iff.mpr h
    have p := PairGlobal.necessary ht hk he s
    obtain ⟨F, link⟩ := p I (PairGlobal.no_anchor.mpr ⟨hi, ci⟩) two
    exact ⟨F, (PairGlobal.link_iff ht hk hi ci).mp link⟩
  · intro tests
    have p : PairGlobal.Tests V ∅ k t E := by
      intro I hI two
      obtain ⟨hi, ci⟩ := PairGlobal.no_anchor.mp hI
      obtain ⟨F, link⟩ := tests I hi ci two
      exact ⟨F, (PairGlobal.link_iff ht hk hi ci).mpr link⟩
    obtain ⟨C, s, unq⟩ := (boundary_anchored_iff (empty_subset V) ht hk he mass divs).mpr p
    exact ⟨C, PairGlobal.plain_iff.mp s, fun D h => unq D (PairGlobal.plain_iff.mpr h)⟩

end SimpleLeave
