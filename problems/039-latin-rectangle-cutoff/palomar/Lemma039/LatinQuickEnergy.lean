module

public import Lemma039.LatinQuickBase
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset

@[expose] public section

/-! Squared lengths in an arbitrary finite system of rational coordinates. -/
open Finset
noncomputable section
namespace LatinQuick
variable {ι : Type} [Fintype ι] {N s : ℕ}

def weight (A : ι → Fin N → ℚ) (z : Fin N) : ℚ := ∑ i, (A i z)^2
def mass (A : ι → Fin N → ℚ) : ℚ := ∑ z, weight A z
def err (A : ι → Fin N → ℚ) (s : ℕ) (T : Finset (Fin N)) : ℚ :=
  ∑ i, (shift s T (A i))^2

theorem weight_nn (A : ι → Fin N → ℚ) (z : Fin N) : 0 ≤ weight A z :=
  sum_nonneg fun _ _ => sq_nonneg _

theorem mass_nn (A : ι → Fin N → ℚ) : 0 ≤ mass A :=
  sum_nonneg fun z _ => weight_nn A z

theorem err_nn (A : ι → Fin N → ℚ) (s : ℕ) (T : Finset (Fin N)) : 0 ≤ err A s T :=
  sum_nonneg fun _ _ => sq_nonneg _

theorem mass_zero (A : ι → Fin N → ℚ) (h : mass A = 0) (s : ℕ) (D : Finset (Fin N)) :
    err A s D = 0 := by
  have hc (i : ι) (z : Fin N) : A i z = 0 := by
    have a : (A i z)^2 ≤ weight A z :=
      single_le_sum (f:= fun j => (A j z)^2) (fun _ _ => sq_nonneg _) (mem_univ i)
    have b : weight A z ≤ mass A :=
      single_le_sum (f:=weight A) (fun _ _ => weight_nn A _) (mem_univ z)
    exact sq_eq_zero_iff.mp (le_antisymm (a.trans (b.trans_eq h)) (sq_nonneg _))
  simp [err,shift,hc]

/-- Nested sets ensure the same edit set controls costs and all cuts. -/
def Edits (T D F : Finset (Fin N)) : Prop :=
  (Disjoint T F ∧ D = T ∪ F) ∨ (Disjoint D F ∧ T = D ∪ F)

theorem edit_card {T D F : Finset (Fin N)} (h : Edits T D F) (hs : D.card = s) :
    |(T.card:ℚ)-s| = F.card := by
  rcases h with ⟨a,b⟩ | ⟨a,b⟩
  · rw [b,card_union_of_disjoint a] at hs
    rw [← hs,Nat.cast_add]
    have u : (0:ℚ) ≤ F.card := Nat.cast_nonneg _
    rw [abs_of_nonpos (by linarith only [u])]
    ring
  · rw [b,card_union_of_disjoint a,hs,Nat.cast_add]
    have u : (0:ℚ) ≤ F.card := Nat.cast_nonneg _
    rw [abs_of_nonneg (by linarith only [u])]
    ring

theorem edited_sq {T D F : Finset (Fin N)} (h : Edits T D F) (s : ℕ) (f : Fin N → ℚ) :
    4*(shift s D f)^2 ≤ 5*(4*(shift s T f)^2 + (F.card:ℚ)*(∑ z ∈ F, (f z)^2)) := by
  have a : (∑ z ∈ F, f z)^2 ≤ (F.card:ℚ)*(∑ z ∈ F, (f z)^2) := by
    simpa using sum_mul_sq_le_sq_mul_sq F (fun _ => (1:ℚ)) f
  have b : (shift s D f - shift s T f)^2 = (∑ z ∈ F, f z)^2 := by
    unfold shift
    rcases h with ⟨u,v⟩ | ⟨u,v⟩
    · rw [v,sum_union u]
      ring
    · rw [v,sum_union u]
      ring
  linarith only [b.trans_le a,sq_nonneg (shift s D f - 5*shift s T f)]

theorem corrected (A : ι → Fin N → ℚ) {T D F : Finset (Fin N)} (he : Edits T D F)
    {Q : ℚ} (hf : ∀ z ∈ F, (N:ℚ)*weight A z ≤ 4*Q)
    (h : (N:ℚ)*err A s T + Q*(F.card:ℚ)^2 ≤ 4*s*Q) :
    (N:ℚ)*err A s D ≤ 20*s*Q := by
  have a := sum_le_sum (s:=univ) fun i _ => edited_sq he s (A i)
  simp only [← mul_sum,sum_add_distrib] at a
  have c : (∑ i, ∑ z ∈ F, A i z ^ 2) = ∑ z ∈ F, weight A z :=
    sum_comm
  rw [c] at a
  have b : (N:ℚ)*(∑ z ∈ F, weight A z) ≤ (F.card:ℚ)*(4*Q) := by
    rw [mul_sum]
    exact (sum_le_sum hf).trans_eq (by rw [sum_const,nsmul_eq_mul])
  unfold err at *
  linarith only [mul_le_mul_of_nonneg_left a (Nat.cast_nonneg (α:=ℚ) N),
    mul_le_mul_of_nonneg_left b (Nat.cast_nonneg (α:=ℚ) F.card), h]

end LatinQuick
end
