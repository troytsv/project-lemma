module

public import Lemma041.FMRows

@[expose] public section

/-!
Index the constructed array by consecutive integers, putting the common one
at index zero. The only combinatorial input is the fixed-type support law.
-/

namespace FreeBalance.Binary
open Finset

variable {F J : Type*} {N M : ℕ} {P : (J → Bool) → Prop} {A : Table N F J}

/-- The precise instance needed of the support theorem. -/
def Law (N : ℕ) (F J : Type*) : Prop :=
  ∀ {s : Finset (Fin N)} {U : F → Finset (Fin N)} {C : Fin N × J → Finset (Fin N)},
    6 ≤ s.card → Covered s U C →
    ∃ d ⊆ s, d.card = (s.card - 1) / 3 ∧
      ∃ B : F → Finset (Fin N ⊕ Fin N),
        Covered (s.disjSum d) B (repeatRows d C) ∧ Canonical (s.disjSum d) B

private theorem first {d : Finset (Fin N)} (len : (positions d).card = M)
    (p : Fin N ⊕ Fin N) (hp : p ∈ positions d) :
    ∃ (e : Fin M ≃ ↥(positions d)) (r : Fin M), r.val = 0 ∧ (e r).val = p := by
  have pos : 0 < M := len ▸ card_pos.mpr ⟨p, hp⟩
  let r : Fin M := ⟨0, pos⟩
  let f : Fin M ≃ ↥(positions d) :=
    (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, len])).symm
  let z : ↥(positions d) := ⟨p, hp⟩
  exact ⟨f.trans (Equiv.swap (f r) z), r, rfl, by simp [z]⟩

theorem index_rows (h : Valid P A) {d : Finset (Fin N)}
    (hd : d.card = (N - 1) / 3) {B : F → Finset (Fin N ⊕ Fin N)}
    (hb : Covered (positions d) B (repeatRows d (classes A)))
    (hc : Canonical (positions d) B) :
    ∃ D : Table (N + (N - 1) / 3) F J, Valid P D ∧ Retains A D ∧ Standard D := by
  have len : (positions d).card = N + (N - 1) / 3 := by
    rw [positions, card_disjSum, card_univ, Fintype.card_fin, hd]
  obtain ⟨p, hp, hcol⟩ := hc
  obtain ⟨e, r, hr, he⟩ := first len p hp
  refine ⟨rewriteRows A B e, legal_and_complete h e hb, ⟨d, hd, e, fun _ _ => rfl⟩,
    r, hr, fun i => ⟨?_, ?_⟩⟩
  · change decide ((e r).val ∈ B i) = true
    rw [he]
    exact decide_eq_true (hcol i).1
  · rw [actual_count A e i (hb.inside i), (hcol i).2, len]

/-- The support law can be supplied by the universal theorem for finite F.
No assumption is made about how many constrained columns there are, which
levels occur, or how many coordinates the predicate couples. -/
theorem matrix (law : Law N F J) (large : 6 ≤ N) (h : Valid P A) :
    ∃ D : Table (N + (N - 1) / 3) F J,
      Valid P D ∧ Retains A D ∧ Standard D ∧ Balanced D := by
  have old : (univ : Finset (Fin N)).card = N := by simp
  obtain ⟨d, _, hd, B, hb, hc⟩ := law (by omega) (prepare (by omega) h)
  rw [old] at hd
  obtain ⟨D, v, kept, std⟩ := index_rows h hd hb hc
  exact ⟨D, v, kept, std, standard_balanced std⟩

end FreeBalance.Binary
