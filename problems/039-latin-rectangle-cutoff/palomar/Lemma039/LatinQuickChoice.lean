module

public import Lemma039.LatinQuickPotential
public import Lemma039.LatinQuickPick
public import Lemma039.LatinQuickEdit
public import Lemma039.LatinQuickSize

@[expose] public section

/-! A prefix budget and an energy budget, for the same set of exactly
the requested size. All coordinates and weights may be arbitrary rationals. -/
open Finset LatinGrid
noncomputable section
namespace LatinQuick
variable {ι : Type} [Fintype ι] {N k s d j : ℕ}

theorem finish (P : Layout k N) (A : ι → Fin N → ℚ)
    {Q : ℚ} (hq : 0 < Q) (hm : mass A ≤ Q) (hs : 2*s ≤ N) (hd : s ≤ d^2)
    (g : Keys N) (hg : ¬Bad P s d j g) (paid : pot A s (sample s g) Q < 4*s*Q) :
    ∃ D F : Finset (Fin N), D.card = s ∧ Edits (sample s g) D F ∧
      (F.card:ℚ) ≤ 2*d ∧ (∀ z ∈ F, (N:ℚ)*weight A z ≤ 4*Q) ∧
      (∀ i u, u ≤ N → |discrepancy P s D i u| ≤ (d:ℚ)*(22+j)) ∧
      (N:ℚ)*err A s D ≤ 20*s*Q := by
  let T := sample s g
  change pot A s T Q < _ at paid
  unfold pot at paid
  have he := mul_nonneg (Nat.cast_nonneg (α:=ℚ) N) (err_nn A s T)
  have hw := mul_nonneg (Nat.cast_nonneg (α:=ℚ) N)
    (sum_nonneg (s:=T) fun z _ => weight_nn A z)
  have cost : (N:ℚ)*(∑ z ∈ T, weight A z) < 4*s*Q := by
    linarith only [paid, he, mul_nonneg hq.le (sq_nonneg ((T.card:ℚ)-s))]
  obtain ⟨D,F,hD,hF,ed⟩ := pick (weight A) T hq hs (weight_nn A) hm cost
  have e : Edits T D F := ed
  have both : (N:ℚ)*err A s T + Q*(F.card:ℚ)^2 ≤ 4*s*Q := by
    rw [← edit_card e hD, sq_abs]
    linarith only [paid,hw]
  have hsize : (F.card:ℚ) ≤ 2*d := by
    apply le_of_sq_le_sq _ (by positivity)
    apply (mul_le_mul_iff_right₀ hq).mp
    have sd : (s:ℚ) ≤ (d:ℚ)^2 := by exact_mod_cast hd
    linarith only [he,both,mul_le_mul_of_nonneg_left sd hq.le]
  exact ⟨D,F,hD,e,hsize,hF,good_prefix P g e hg hsize,corrected A e hF both⟩

/-- No artificial +1 is charged to energy, even if it vanishes. The case
s = 0 includes the board with no labels. -/
theorem quick (P : Layout k N) (A : ι → Fin N → ℚ) (hs : 2*s ≤ N) (hd : s ≤ d^2)
    (hj : 16*k*(N+1) ≤ 2^j) :
    ∃ D : Finset (Fin N), D.card = s ∧
      (∀ i u, u ≤ N → |discrepancy P s D i u| ≤ (d:ℚ)*(22+j)) ∧
      (N:ℚ)*err A s D ≤ 20*s*mass A := by
  by_cases zero : s = 0
  · subst s
    refine ⟨∅,rfl,?_,?_⟩
    · intro i u _
      simp only [discrepancy,filter_empty,card_empty,Nat.cast_zero,zero_div,zero_mul,
        sub_zero,abs_zero]
      positivity
    · simp [err,shift]
  have h : 0 < s := Nat.pos_of_ne_zero zero
  have : NeZero N := ⟨by omega⟩
  let Q := if mass A = 0 then 1 else mass A
  have pos : 0 < Q := by
    unfold Q
    split
    · exact zero_lt_one
    · exact lt_of_le_of_ne (mass_nn A) (Ne.symm (by assumption))
  have hm : mass A ≤ Q := by
    unfold Q
    split
    · exact (le_of_eq (by assumption : mass A = 0)).trans zero_le_one
    · exact le_rfl
  obtain ⟨g,b,c⟩ := one_sample P A pos hm h (by omega) hd hj
  obtain ⟨D,_,count,_,_,_,pref,energy⟩ := finish P A pos hm hs hd g b c
  refine ⟨D,count,pref,?_⟩
  by_cases z : mass A = 0
  · rw [mass_zero A z,z,mul_zero,mul_zero]
  · simpa only [Q,ite_eq_right z] using energy

end LatinQuick
end
