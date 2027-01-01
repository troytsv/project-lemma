import Slots

/-!
Assembly on the original labels. L x describes the entire list at a light
point x. Agreement is derived from the two support tests, never supplied.
The candidate family also includes all blocks with no light point.
-/

namespace SimpleLeave

open Finset

universe u

variable {α : Type u} [DecidableEq α]

structure Pencil (V A : Finset α) (k t : ℕ) (E : Family α)
    (x : α) (X : Family α) : Prop where
  small : X.card < t
  mass : (star E x).card = X.card * k.choose t
  blocks : ∀ B ∈ X, B ∈ faces V A (k + 1) ∧ x ∈ B
  rows : ∀ T ∈ faces V A (t + 1), x ∈ T → (T ∈ E ↔ ∃ B ∈ X, T ⊆ B)

variable {V A H B : Finset α} {x y : α} {k t m : ℕ} {E X Y : Family α}

/-- Both anchors are charged, even when x and y coincide. -/
theorem Pencil.agree (ht : t ≤ k)
    (p : Pencil V A k t E x X) (q : Pencil V A k t E y Y)
    (hB : B ∈ X) (hy : y ∈ B) : B ∈ Y := by
  obtain ⟨hb, hx⟩ := p.blocks B hB
  obtain ⟨hBV, hAB, hc⟩ := mem_faces.mp hb
  have inc : insert y (insert x A) ⊆ B :=
    insert_subset_iff.mpr ⟨hy, insert_subset_iff.mpr ⟨hx, hAB⟩⟩
  refine force_block (C := Y) inc (A.card + (t + 1)) ?_ (by omega) ?_ ?_
  · have h₁ := card_insert_le x A
    have h₂ := card_insert_le y (insert x A)
    have h₃ := q.small
    omega
  · intro R hR
    exact ((mem_faces.mp (q.blocks R hR).1).2.2.trans hc.symm).le
  · intro T hTB hinc htc
    obtain ⟨hyT, hxA⟩ := insert_subset_iff.mp hinc
    obtain ⟨hxT, hAT⟩ := insert_subset_iff.mp hxA
    have hf : T ∈ faces V A (t + 1) := mem_faces.mpr ⟨hTB.trans hBV, hAT, htc⟩
    exact (q.rows T hf hyT).mp ((p.rows T hf hxT).mpr ⟨B, hB, hTB⟩)

def candidates (V A H : Finset α) (r : ℕ) (L : α → Family α) : Family α :=
  (faces V A r).filter (fun B => ∀ y ∈ B, y ∉ H → B ∈ L y)

/-- Any m candidates have the correct rows. This implication uses only
the local counts and support, without assuming pairwise agreement. -/
theorem solve_candidates {C : Family α} {L : α → Family α}
    (ha : A ⊆ H) (ht : t ≤ k) (pos : 0 < m)
    (he : E ⊆ faces V A (t + 1)) (mass : E.card = m * (k + 1).choose (t + 1))
    (heavy : ∀ x ∈ V \ A, x ∈ H → m * k.choose t ≤ (star E x).card)
    (p : ∀ x ∈ V \ H, Pencil V A k t E x (L x))
    (sub : C ⊆ candidates V A H (k + 1) L) (cs : C.card = m) :
    Solves V A (k + 1) (t + 1) m E C := by
  have hc : C ⊆ faces V A (k + 1) := sub.trans (filter_subset _ _)
  have light : ∀ x, x ∉ H → star C x ⊆ L x := by
    intro x hx B hB
    obtain ⟨hb, hin⟩ := mem_filter.mp hB
    exact (mem_filter.mp (sub hb)).2 x hin hx
  have cap : ∀ x ∈ V \ A, (star C x).card * k.choose t ≤ (star E x).card := by
    intro x hx
    by_cases h : x ∈ H
    · have le : (star C x).card ≤ m :=
        (card_filter_le C (fun B => x ∈ B)).trans cs.le
      exact (Nat.mul_le_mul_right _ le).trans (heavy x hx h)
    · have h' : x ∈ V \ H := mem_sdiff.mpr ⟨(mem_sdiff.mp hx).1, h⟩
      rw [(p x h').mass]
      exact Nat.mul_le_mul_right _ (card_le_card (light x h))
  have tight := saturated hc cs he mass cap
  have dk : 0 < k.choose t := Nat.choose_pos ht
  refine exact_rows hc cs he mass ?_
  intro T hT
  have hTV := (mem_faces.mp (he hT)).1
  by_cases h : T ⊆ H
  · obtain ⟨B, hB⟩ := card_pos.mp (show 0 < C.card by rw [cs]; exact pos)
    refine ⟨B, hB, ?_⟩
    intro x hx
    by_cases a : x ∈ A
    · exact (mem_faces.mp (hc hB)).2.1 a
    · have hv : x ∈ V \ A := mem_sdiff.mpr ⟨hTV hx, a⟩
      have le := Nat.le_of_mul_le_mul_right
        ((heavy x hv (h hx)).trans (tight x hv).ge) dk
      have eq : star C x = C :=
        eq_of_subset_of_card_le (filter_subset _ _) (cs.le.trans le)
      have hin : B ∈ star C x := by rw [eq]; exact hB
      exact (mem_filter.mp hin).2
  · obtain ⟨x, hx, hn⟩ := Finset.not_subset.mp h
    have hv : x ∈ V \ A := mem_sdiff.mpr ⟨hTV hx, fun a => hn (ha a)⟩
    have px := p x (mem_sdiff.mpr ⟨hTV hx, hn⟩)
    have eq : star C x = L x := eq_of_subset_of_card_le (light x hn)
      (Nat.le_of_mul_le_mul_right (px.mass.symm.trans (tight x hv).symm).le dk)
    obtain ⟨B, hB, hTB⟩ := (px.rows T (he hT) hx).mp hT
    rw [← eq] at hB
    exact ⟨B, (mem_filter.mp hB).1, hTB⟩

/-- For fixed lists the counting step needs only agreement on their common
labels. The rank inequality on m does not enter this step. -/
theorem assemble_lists {L : α → Family α} (ha : A ⊆ H) (hv : H ⊆ V)
    (ht : t ≤ k) (pos : 0 < m) (he : E ⊆ faces V A (t + 1))
    (mass : E.card = m * (k + 1).choose (t + 1))
    (heavy : ∀ x ∈ V \ A, x ∈ H → m * k.choose t ≤ (star E x).card)
    (p : ∀ x ∈ V \ H, Pencil V A k t E x (L x))
    (agree : ∀ x ∈ V \ H, ∀ y ∈ V \ H, ∀ B ∈ L x, y ∈ B → B ∈ L y) :
    ∃ C, Solves V A (k + 1) (t + 1) m E C := by
  let P := candidates V A H (k + 1) L
  have hp : P ⊆ faces V A (k + 1) := filter_subset _ _
  have full : faces H A (k + 1) ⊆ P := by
    intro B hB
    exact mem_filter.mpr ⟨faces_mono hv hB,
      fun y hy hn => (hn ((mem_faces.mp hB).1 hy)).elim⟩
  have cov : ∀ T ∈ E, ¬ T ⊆ H → ∃ B ∈ P, T ⊆ B := by
    intro T hT hn
    obtain ⟨x, hx, nx⟩ := Finset.not_subset.mp hn
    have xlight : x ∈ V \ H := mem_sdiff.mpr ⟨(mem_faces.mp (he hT)).1 hx, nx⟩
    have px := p x xlight
    obtain ⟨B, hB, hTB⟩ := (px.rows T (he hT) hx).mp hT
    have f := (px.blocks B hB).1
    refine ⟨B, mem_filter.mpr ⟨f, ?_⟩, hTB⟩
    intro y hy ny
    exact agree x xlight y (mem_sdiff.mpr ⟨(mem_faces.mp f).1 hy, ny⟩) B hB hy
  obtain ⟨C, sub, cs⟩ := exists_subset_card_eq
    (enough_candidates ht ha he mass hp full cov)
  exact ⟨C, solve_candidates ha ht pos he mass heavy p sub cs⟩

/-- Standalone local-to-global step. No compatible choices are assumed.
Each requested list must be short enough to compare at two labels. -/
theorem assemble (hAV : A ⊆ V) (ht : t ≤ k) (pos : 0 < m)
    (he : E ⊆ faces V A (t + 1)) (mass : E.card = m * (k + 1).choose (t + 1))
    (child : ∀ x ∈ V \ A, (star E x).card < m * k.choose t →
      ∃ X, Pencil V A k t E x X) :
    ∃ C, Solves V A (k + 1) (t + 1) m E C := by
  let H := V.filter (fun x => x ∈ A ∨ m * k.choose t ≤ (star E x).card)
  have ha : A ⊆ H := fun x hx => mem_filter.mpr ⟨hAV hx, Or.inl hx⟩
  have hv : H ⊆ V := filter_subset _ _
  have heavy : ∀ x ∈ V \ A, x ∈ H → m * k.choose t ≤ (star E x).card := by
    intro x hx h
    exact (mem_filter.mp h).2.resolve_left (mem_sdiff.mp hx).2
  have choices : ∀ x, ∃ X, x ∈ V \ H → Pencil V A k t E x X := by
    intro x
    by_cases h : x ∈ V \ H
    · obtain ⟨hx, hn⟩ := mem_sdiff.mp h
      have lt : (star E x).card < m * k.choose t :=
        lt_of_not_ge (fun ge => hn (mem_filter.mpr ⟨hx, Or.inr ge⟩))
      obtain ⟨X, hX⟩ := child x (mem_sdiff.mpr ⟨hx, fun a => hn (ha a)⟩) lt
      exact ⟨X, fun _ => hX⟩
    · exact ⟨∅, fun hx => (h hx).elim⟩
  let L := fun x => Classical.choose (choices x)
  have p : ∀ x ∈ V \ H, Pencil V A k t E x (L x) :=
    fun x => Classical.choose_spec (choices x)
  refine assemble_lists (L := L) ha hv ht pos he mass heavy p ?_
  intro x hx y hy B hB hyB
  exact (p x hx).agree ht (p y hy) hB hyB

end SimpleLeave
