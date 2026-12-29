module

public import Lemma041.FMInput

@[expose] public section

/-!
Keep each old constrained tuple once, and one extra copy for each selected
index. The free coordinates can be reassigned on the entire enlarged table.
-/

namespace FreeBalance.Binary
open Finset

variable {F J : Type*} {N M : ℕ}

def positions (d : Finset (Fin N)) : Finset (Fin N ⊕ Fin N) :=
  (univ : Finset (Fin N)).disjSum d

def Retains (A : Table N F J) (D : Table M F J) : Prop :=
  ∃ d : Finset (Fin N), d.card = (N - 1) / 3 ∧
    ∃ e : Fin M ≃ ↥(positions d), ∀ r j,
      D r (.inr j) = A (Sum.elim id id (e r).val) (.inr j)

variable {d : Finset (Fin N)} {B : F → Finset (Fin N ⊕ Fin N)}

def rewriteRows (A : Table N F J) (B : F → Finset (Fin N ⊕ Fin N))
    (e : Fin M ≃ ↥(positions d)) : Table M F J :=
  fun r => Sum.elim (fun i => decide ((e r).val ∈ B i))
    (fun j => A (Sum.elim id id (e r).val) (.inr j))

private theorem obtainRow (e : Fin M ≃ ↥(positions d)) {x} (hx : x ∈ positions d) :
    ∃ r, (e r).val = x :=
  ⟨e.symm ⟨x, hx⟩, by simp⟩

private theorem pick (s T : Finset (Fin N ⊕ Fin N)) (a : Bool) :
    ∃ X, Side s T X ∧ ∀ x ∈ X, decide (x ∈ T) = a := by
  cases a
  · exact ⟨s \ T, Or.inr rfl, fun _ hx => decide_eq_false (mem_sdiff.mp hx).2⟩
  · exact ⟨T, Or.inl rfl, fun _ hx => decide_eq_true hx⟩

theorem class_copy (A : Table N F J) (r : Fin N) (j : J) {x}
    (hx : x ∈ repeatRows d (classes A) (r, j)) :
    A (Sum.elim id id x) (.inr j) = A r (.inr j) := by
  cases x with
  | inl u => exact (mem_filter.mp (inl_mem_disjSum.mp hx)).2
  | inr u => exact (mem_filter.mp (mem_inter.mp (inr_mem_disjSum.mp hx)).1).2

variable {A : Table N F J}

private theorem mixed (e : Fin M ≃ ↥(positions d))
    (hb : Covered (positions d) B (repeatRows d (classes A)))
    (r : Fin N) (i : F) (j : J) (a : Bool) :
    ∃ u, rewriteRows A B e u (.inl i) = a ∧
      rewriteRows A B e u (.inr j) = A r (.inr j) := by
  obtain ⟨X, side, val⟩ := pick (positions d) (B i) a
  obtain ⟨x, hx, hc⟩ := hb.cross i (r, j) X side
  obtain ⟨u, hu⟩ := obtainRow e (side.inside (hb.inside i) hx)
  refine ⟨u, ?_, ?_⟩
  · change decide ((e u).val ∈ B i) = a
    rw [hu]
    exact val x hx
  · change A (Sum.elim id id (e u).val) (.inr j) = _
    rw [hu]
    exact class_copy A r j hc

/-- Every old pair of entries survives somewhere, including both orders of
a mixed pair. The rows witnessing different pairs may be different. -/
theorem pairs (e : Fin M ≃ ↥(positions d))
    (hb : Covered (positions d) B (repeatRows d (classes A)))
    (r : Fin N) (i j : F ⊕ J) (ne : i ≠ j) :
    ∃ u, rewriteRows A B e u i = A r i ∧ rewriteRows A B e u j = A r j := by
  match i, j with
  | .inl i, .inl k =>
    obtain ⟨X, sx, ax⟩ := pick (positions d) (B i) (A r (.inl i))
    obtain ⟨Y, sy, ay⟩ := pick (positions d) (B k) (A r (.inl k))
    obtain ⟨x, hx, hy⟩ := hb.pair i k (fun p => ne (congrArg Sum.inl p)) X sx Y sy
    obtain ⟨u, hu⟩ := obtainRow e (sx.inside (hb.inside i) hx)
    refine ⟨u, ?_, ?_⟩
    · change decide ((e u).val ∈ B i) = _
      rw [hu]
      exact ax x hx
    · change decide ((e u).val ∈ B k) = _
      rw [hu]
      exact ay x hy
  | .inl i, .inr j => exact mixed e hb r i j (A r (.inl i))
  | .inr j, .inl i =>
    obtain ⟨u, ha, hb'⟩ := mixed e hb r i j (A r (.inl i))
    exact ⟨u, hb', ha⟩
  | .inr j, .inr l =>
    have hx : Sum.inl r ∈ positions d := inl_mem_disjSum.mpr (mem_univ _)
    obtain ⟨u, hu⟩ := obtainRow e hx
    refine ⟨u, ?_, ?_⟩ <;> simp [rewriteRows, hu]

theorem legal_and_complete {P : (J → Bool) → Prop} (h : Valid P A)
    (e : Fin M ≃ ↥(positions d))
    (hb : Covered (positions d) B (repeatRows d (classes A))) :
    Valid P (rewriteRows A B e) := by
  refine ⟨fun u => h.1 (Sum.elim id id (e u).val), ?_⟩
  intro i j ne a b ext
  obtain ⟨r, ha, hb'⟩ := h.2 i j ne a b ext
  obtain ⟨u, hi, hj⟩ := pairs e hb r i j ne
  exact ⟨u, hi.trans ha, hj.trans hb'⟩

theorem actual_count (A : Table N F J) (e : Fin M ≃ ↥(positions d)) (i : F)
    (hs : B i ⊆ positions d) :
    count (rewriteRows A B e) i true = (B i).card := by
  unfold count
  apply card_bij (fun u _ => (e u).val)
  · intro u hu
    simpa [rewriteRows] using (mem_filter.mp hu).2
  · intro u _ v _ eq
    exact e.injective (Subtype.ext eq)
  · intro x hx
    obtain ⟨u, hu⟩ := obtainRow e (hs hx)
    refine ⟨u, mem_filter.mpr ⟨mem_univ _, ?_⟩, hu⟩
    change decide ((e u).val ∈ B i) = true
    rw [hu]
    exact decide_eq_true hx

end FreeBalance.Binary
