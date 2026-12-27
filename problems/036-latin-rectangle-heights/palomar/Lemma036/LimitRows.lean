module

public import Lemma036.LimitRank
public import Lemma036.LimitBins
public import Mathlib.Algebra.Group.Fin.Basic

@[expose] public section

open LatinGrid LatinRectangle
noncomputable section
namespace LatinLimit
variable {n N k s : ℕ}

/-- At equal height and width we can start with any cyclic square. -/
theorem square (hk : 2 ≤ k) : Nonempty (Rectangle k k) := by
  let : NeZero k := ⟨by omega⟩
  let map (i : Fin k) := fun x : Fin k => x+i
  have hin (i : Fin k) : Function.Injective (map i) := fun _ _ h => add_right_cancel h
  refine ⟨⟨fun i => Equiv.ofBijective _ (Finite.injective_iff_bijective.mp (hin i)), ?_⟩⟩
  intro x i j h
  exact add_left_cancel (show x+i = x+j from h)

theorem latinize (hk : 2 ≤ k) (hkn : k ≤ n) (P : Layout k n) :
    ∃ R : Rectangle k n, ∀ i x, |((R.pos i x).val:ℚ) - (P i x).val| ≤ 2*(k:ℚ) := by
  rcases hkn.eq_or_lt with h|h
  · subst n
    obtain ⟨R⟩ := square hk
    refine ⟨R,fun i x => ?_⟩
    have h₁ : ((R.pos i x).val:ℚ) ≤ k := by exact_mod_cast (R.pos i x).isLt.le
    have h₂ : ((P i x).val:ℚ) ≤ k := by exact_mod_cast (P i x).isLt.le
    apply abs_le.mpr
    constructor <;> linarith only [h₁,h₂,Nat.cast_nonneg (α:=ℚ) (R.pos i x).val,
      Nat.cast_nonneg (α:=ℚ) (P i x).val]
  exact repair_layout hk h P

/-- Old symbols live in Fin N. New symbols are the indices of the draws,
including distinct indices with the same parent. All rows use the same draw. -/
def paint (hk : 2 ≤ k) (hkn : k ≤ n) (P : Layout k N) (g : Fin n → Fin N) :
    Rectangle k n :=
  (latinize hk hkn (fun i => rankRow (P i) g)).choose

theorem near_rank (hk : 2 ≤ k) (hkn : k ≤ n) (P : Layout k N) (g : Fin n → Fin N)
    (i : Fin k) (x : Fin n) :
    |(((paint hk hkn P g).pos i x).val:ℚ) - (rankRow (P i) g x).val| ≤ 2*(k:ℚ) :=
  (latinize hk hkn (fun j => rankRow (P j) g)).choose_spec i x

def move (hk : 2 ≤ k) (hkn : k ≤ n) (P : Layout k N) (g : Fin n → Fin N)
    (i : Fin k) (x : Fin n) : ℚ :=
  |(((paint hk hkn P g).pos i x).val:ℚ) - n/(N:ℚ)*((P i (g x)).val+1/2)|

theorem mean_move [NeZero N] (hk : 2 ≤ k) (hkn : k ≤ n) (P : Layout k N)
    (i : Fin k) (x : Fin n) (hs : 0 < s) (hn : n ≤ s^2) :
    avg (fun g => move hk hkn P g i x) ≤ 2*(k:ℚ) + (1 + n/(N:ℚ)/2 + (s:ℚ)/2) := by
  have h (g : Fin n → Fin N) : move hk hkn P g i x ≤
      2*(k:ℚ) + |((rankRow (P i) g x).val:ℚ) - n/(N:ℚ)*((P i (g x)).val+1/2)| :=
    (abs_triangle _ ((rankRow (P i) g x).val:ℚ) _).trans
      (add_le_add_left (near_rank hk hkn P g i x) _)
  refine (ave_mono h).trans ?_
  rw [ave_add,ave_const]
  exact add_le_add_right (rank_error (P i) x hs hn) _

end LatinLimit
end
