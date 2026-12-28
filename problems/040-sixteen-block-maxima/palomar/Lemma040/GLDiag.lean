module

public import Lemma040.GLView
public import Lemma040.GLParallel

@[expose] public section

namespace Capacity16.Grid
open Finset
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 2400

variable {T : Family} {w : Mask → Nat} {m h : Nat}

private def diagOn (T : Family) (L : Mask) : Family :=
  T.filter (fun X => cell X = L)

private theorem diag_sep (T : Family) {A B : Mask} (ne : A ≠ B) :
    Disjoint (diagOn T A) (diagOn T B) := by
  apply disjoint_left.mpr
  intro X hx hy
  exact ne ((mem_filter.mp hx).2.symm.trans (mem_filter.mp hy).2)

private theorem diag_limit (d : View T w m h) (A B C : Mask)
    (ab : A ≠ B ∧ Disjoint A B) (ac : A ≠ C ∧ Disjoint A C)
    (bc : B ≠ C ∧ Disjoint B C)
    (ha : m ≤ 2 * (∑ X ∈ diagOn T A, w X))
    (hb : m ≤ 2 * (∑ X ∈ diagOn T B, w X))
    (hc : m ≤ 2 * (∑ X ∈ diagOn T C, w X)) : False := by
  have agree {L R : Mask} (sep : Disjoint L R) :
      ∀ X ∈ diagOn T L, ∀ Y ∈ diagOn T R, core X = core Y ∨ tag X = tag Y := by
    intro X hx Y hy
    obtain ⟨xt, ex⟩ := mem_filter.mp hx
    obtain ⟨yt, ey⟩ := mem_filter.mp hy
    apply d.agree X xt Y yt
    rw [ex, ey]
    exact sep
  exact parallel (U := diagOn T A) (V := diagOn T B) (W := diagOn T C)
    (c := core) (t := tag) d.mp d.pos
    (filter_subset _ _) (filter_subset _ _) (filter_subset _ _)
    (diag_sep T ab.1) (diag_sep T ac.1) (diag_sep T bc.1)
    (agree ab.2) (agree ac.2) (agree bc.2) d.cm d.tm ha hb hc

private theorem diag_split (d : View T w m h) (onD : ∀ X ∈ T, cell X ∈ lines)
    (A B : Mask) (i : Nat) (hi : i ∈ cells)
    (pair : A ≠ B ∧ ∀ L ∈ lines, i ∈ L ↔ L = A ∨ L = B) :
    (∑ X ∈ diagOn T A, w X) + (∑ X ∈ diagOn T B, w X) = m := by
  have split : crossing T i = diagOn T A ∪ diagOn T B := by
    apply Finset.ext
    intro X
    simp only [crossing, diagOn, mem_filter, mem_union]
    constructor
    · rintro ⟨ht, hi'⟩
      exact ((pair.2 _ (onD X ht)).mp hi').imp (fun e => ⟨ht, e⟩) (fun e => ⟨ht, e⟩)
    · rintro (⟨ht, e⟩ | ⟨ht, e⟩)
      · exact ⟨ht, (pair.2 _ (onD X ht)).mpr (Or.inl e)⟩
      · exact ⟨ht, (pair.2 _ (onD X ht)).mpr (Or.inr e)⟩
  rw [← sum_union (diag_sep T pair.1), ← split]
  exact d.visits i hi

/-- Five crossings suffice: all positive lines meet n0, and all negative lines meet p0. -/
theorem has_off (d : View T w m h) : ∃ X ∈ T, cell X ∉ lines := by
  by_contra bad
  have onD : ∀ X ∈ T, cell X ∈ lines := by
    intro X hx
    by_contra off
    exact bad ⟨X, hx, off⟩
  have a := diag_split d onD p0 n0 1 (by decide) (by decide)
  have b := diag_split d onD p1 n0 6 (by decide) (by decide)
  have c := diag_split d onD p2 n0 9 (by decide) (by decide)
  have f := diag_split d onD p0 n1 10 (by decide) (by decide)
  have g := diag_split d onD p0 n2 5 (by decide) (by decide)
  by_cases hp : m ≤ 2 * (∑ X ∈ diagOn T p0, w X)
  · exact diag_limit d p0 p1 p2 (by decide) (by decide) (by decide) hp (by omega) (by omega)
  · exact diag_limit d n0 n1 n2 (by decide) (by decide) (by decide)
      (by omega) (by omega) (by omega)

end Capacity16.Grid
