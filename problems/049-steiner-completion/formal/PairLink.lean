import AllWidths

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

/-- Fix i more labels, without changing the representation of a row. -/
private theorem fix_rank (hi : I ∈ faces V A i) (le : i ≤ t) :
    T ∈ faces V I (t - i) ↔ T ∈ faces V A t ∧ I ⊆ T := by
  obtain ⟨_, hai, ci⟩ := mem_faces.mp hi
  rw [mem_faces, mem_faces]
  constructor
  · rintro ⟨htv, hit, ct⟩
    exact ⟨⟨htv, hai.trans hit, by omega⟩, hit⟩
  · rintro ⟨⟨htv, _, ct⟩, hit⟩
    exact ⟨htv, hit, by omega⟩

/-- A solution induces an exact solution at every anchor, and determines
the number of rows through that anchor even when there are no such rows. -/
theorem restrict_split (s : Solves V A k t m E C) (he : E ⊆ faces V A t)
    (hi : I ∈ faces V A i) (it : i ≤ t) (ik : i ≤ k) :
    Solves V I (k - i) (t - i) (load C I)
        (E.filter (fun T => I ⊆ T)) (C.filter (fun B => I ⊆ B)) ∧
      load E I = load C I * (k - i).choose (t - i) := by
  let Q := E.filter (fun T => I ⊆ T)
  let F := C.filter (fun B => I ⊆ B)
  have rows : Q ⊆ faces V I (t - i) := by
    intro T hT
    obtain ⟨h, sub⟩ := mem_filter.mp hT
    exact (fix_rank hi it).mpr ⟨he h, sub⟩
  have sol : Solves V I (k - i) (t - i) (load C I) Q F := by
    refine ⟨?_, rfl, ?_⟩
    · intro B hB
      obtain ⟨h, sub⟩ := mem_filter.mp hB
      exact (fix_rank hi ik).mpr ⟨s.blocks h, sub⟩
    · intro T hT
      obtain ⟨hf, sub⟩ := (fix_rank hi it).mp hT
      have through : load F T = load C T := by
        unfold load F
        apply congrArg Finset.card
        ext B
        simp only [mem_filter]
        exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, sub.trans h.2⟩, h.2⟩⟩
      rw [through, s.rows T hf]
      simp only [Q, mem_filter, sub, and_true]
  refine ⟨sol, ?_⟩
  have inside : (faces V I (t - i)).filter (fun T => T ∈ Q) = Q := by
    ext T
    rw [mem_filter]
    exact ⟨fun h => h.2, fun h => ⟨rows h, h⟩⟩
  change Q.card = _
  calc
    Q.card = ∑ T ∈ faces V I (t - i), if T ∈ Q then 1 else 0 := by
      rw [← sum_filter, inside, ← card_eq_sum_ones]
    _ = ∑ T ∈ faces V I (t - i), load F T :=
      sum_congr rfl (fun T hT => (sol.rows T hT).symm)
    _ = _ := by rw [count_rows sol.blocks, sol.size]

def Tests (V A : Finset α) (k t : ℕ) (E : Family α) : Prop :=
  ∀ I ∈ faces V A (t - 2),
    load E I = 2 * (k - (t - 2)).choose 2 →
    ∃ F, Solves V I (k - (t - 2)) 2 2 (E.filter (fun T => I ⊆ T)) F

theorem necessary (ht : 2 ≤ t) (hk : t < k) (he : E ⊆ faces V A t)
    (s : Solves V A k t m E C) : Tests V A k t E := by
  intro I hi two
  obtain ⟨link, count⟩ := restrict_split s he hi (by omega) (by omega)
  rw [show t - (t - 2) = 2 by omega] at link count
  have size : load C I = 2 := Nat.eq_of_mul_eq_mul_right
    (Nat.choose_pos (show 2 ≤ k - (t - 2) by omega)) (count.symm.trans two)
  rw [size] at link
  exact ⟨_, link⟩

/-- Taking a star does not alter the test at an anchor containing x. -/
theorem Tests.child {x : α} (p : Tests V A (k + 1) (t + 1) E)
    (ht : 2 ≤ t) (hx : x ∉ A) : Tests V (insert x A) k t (star E x) := by
  intro I hi two
  obtain ⟨hf, hin⟩ := (next_face hx).mp hi
  have hp : I ∈ faces V A (t + 1 - 2) := by
    rw [show t + 1 - 2 = t - 2 + 1 by omega]
    exact hf
  have test := p I hp
  rw [show k + 1 - (t + 1 - 2) = k - (t - 2) by omega] at test
  rw [load_star hin] at two
  have same : (star E x).filter (fun T => I ⊆ T) = E.filter (fun T => I ⊆ T) := by
    ext T
    simp only [star, mem_filter]
    exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, h.2 hin⟩, h.2⟩⟩
  rw [same]
  exact test two

end PairGlobal
end SimpleLeave
