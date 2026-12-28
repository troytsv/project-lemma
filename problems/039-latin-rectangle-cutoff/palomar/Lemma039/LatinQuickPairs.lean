module

public import Lemma039.LatinQuickChoice
public import Lemma039.LatinShortPhysical

@[expose] public section

/-! Apply the rational deletion lemma on all ordered pairs of the original
layout, then cast into the real physical transfer without rescaling. -/
open Finset LatinGrid LatinShort
noncomputable section
namespace LatinQuick

variable {N k n s d j : ℕ}

def pairs (P : Layout k N) (i : Fin N × Fin N) (z : Fin N) : ℚ :=
  coeff P i.1 i.2 z

theorem mass_pairs (P : Layout k N) : (mass (pairs P):ℝ) = energy P := by
  have h : mass (pairs P) =
      ∑ i : Fin N × Fin N, ∑ z, (coeff P i.1 i.2 z)^2 := sum_comm
  rw [h,Fintype.sum_prod_type]
  simp only [energy,Rat.cast_sum,Rat.cast_pow]

theorem err_pairs (P : Layout k N) (D : Finset (Fin N)) :
    (err (pairs P) D.card D:ℝ) = loss P D := by
  simp only [err,loss,Fintype.sum_prod_type,Rat.cast_sum,Rat.cast_pow]
  rfl

/-- The two budgets concern precisely the same set of s original labels. -/
theorem common (P : Layout k N) (hs : 2*s ≤ N) (hd : s ≤ d^2)
    (hj : 16*k*(N+1) ≤ 2^j) :
    ∃ D : Finset (Fin N), D.card = s ∧ Prefix P D ((d:ℝ)*(22+j)) ∧
      (N:ℝ)*loss P D ≤ 20*D.card*energy P := by
  obtain ⟨D,hD,hc,ha⟩ := quick P (pairs P) hs hd hj
  subst s
  refine ⟨D,rfl,?_,?_⟩
  · intro i u hu
    have h := (Rat.cast_le (K:=ℝ)).mpr (hc i u hu)
    unfold discrepancy at h
    push_cast at h
    exact h
  · rw [← err_pairs P D, ← mass_pairs P]
    have h := (Rat.cast_le (K:=ℝ)).mpr ha
    push_cast at h
    exact h

theorem names {D : Finset (Fin N)} (hn : n + D.card = N) :
    Nonempty (LatinShort.Enum D n) := by
  have h : n = N-D.card := by omega
  subst n
  exact ⟨enumerate D⟩

theorem exact_size (P : Layout k N) (hn : n+s = N) (hs : s ≤ n)
    (hj : 16*k*(N+1) ≤ 2^j) :
    ∃ D : Finset (Fin N), D.card = s ∧ Nonempty (LatinShort.Enum D n) ∧
      Prefix P D ((ceilRoot s:ℝ)*(22+j)) ∧ (N:ℝ)*loss P D ≤ 20*s*energy P := by
  obtain ⟨D,c,a,b⟩ := common P (by omega : 2*s ≤ N) (root_le_sq s) hj
  exact ⟨D,c,names (by omega),a,by rw [c] at b; exact b⟩

end LatinQuick
end
