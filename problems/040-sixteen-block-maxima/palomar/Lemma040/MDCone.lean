module

public import Lemma040.MDTest

@[expose] public section

namespace Cov.MinDual
open Cov.Pack
set_option autoImplicit false

private theorem sum_mono (A : List Nat) (f g : Nat → Nat)
    (point : ∀ a ∈ A, f a ≤ g a) : (A.map f).sum ≤ (A.map g).sum := by
  induction A with
  | nil => exact Nat.le_refl _
  | cons a A ih =>
    simp only [List.map_cons, List.sum_cons]
    exact Nat.add_le_add (point a (.head _)) (ih (fun b hb => point b (.tail a hb)))

/-- Both the diagonal and the old-row contribution to the head column
    are nondecreasing. Only the head row can change in retained columns. -/
theorem reuse {p h : Nat} {A : List Nat} {x y d : Nat} {u : List Nat}
    (good : Good A x) (diag : coeff y y ≤ 3) (more : Cone.dominates A x y)
    (old : Cert p h (y :: A) d u) : Cert p h (x :: A) d u := by
  obtain ⟨pos, len, cost, rows, total⟩ := old
  cases u with
  | nil => simp at len
  | cons v w =>
    have diagonal : coeff y y ≤ coeff x x := by
      rw [Cone.coeff_diag good.1]
      exact diag
    have first : column (y :: A) (v :: w) y ≤ column (x :: A) (v :: w) x := by
      simp only [column_cons]
      exact Nat.add_le_add (Nat.mul_le_mul_right _ diagonal) (Cone.mono more w)
    have rest : ∀ z ∈ A, column (y :: A) (v :: w) z ≤ column (x :: A) (v :: w) z := by
      intro z hz
      simp only [column_cons]
      exact Nat.add_le_add (Nat.mul_le_mul_right _ (more z hz)) (Nat.le_refl _)
    refine ⟨pos, len, cost, ?_, Nat.le_trans total ?_⟩
    · intro z hz
      rcases List.mem_cons.mp hz with rfl | mem
      · exact Nat.le_trans (rows y (.head _)) first
      exact Nat.le_trans (rows z (.tail _ mem)) (rest z mem)
    · simp only [List.map_cons, List.sum_cons]
      exact Nat.add_le_add first (sum_mono A _ _ rest)

theorem covered {p h : Nat} {A cuts : List Nat} {x : Nat}
    (good : Good A x) (ok : cuts.all (cut p h A) = true)
    (hit : (Cone.region A cuts).testBit x = true) : ∃ d u, Cert p h (x :: A) d u := by
  obtain ⟨n, hn, more⟩ := Cone.in_region hit
  obtain ⟨diag, old⟩ := (cut_iff p h A n).mp (List.all_eq_true.mp ok n hn)
  exact ⟨denom n, ys A n, reuse good diag more old⟩

end Cov.MinDual
