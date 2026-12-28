module

public import Lemma039.LatinBTGrid
public import Lemma039.LatinBTDet

@[expose] public section

open Finset LatinPhase
noncomputable section
namespace LatinBetween

variable {m : ℕ} [NeZero m]

omit [NeZero m] in
theorem dot_move (b u v : H m) (i : ℕ) :
    dot b (v + shift u i) = dot b v + dot b u * (i:ZMod m) := by
  simp only [shift,dot,Prod.fst_add,Prod.snd_add]
  ring

theorem step_period {a g : ℕ} (hm : g*a=m) (i : ℕ) :
    Period ((i:ℝ)/a) (arg ((g:ZMod m) * (i:ZMod m))) := by
  have hg : (g:ℝ) ≠ 0 := by
    have : g ≠ 0 := fun r => NeZero.ne m (by rw [← hm,r,zero_mul])
    exact_mod_cast this
  have h : ((g*i:ℕ):ℝ)/m = (i:ℝ)/a := by
    rw [← hm, Nat.cast_mul, Nat.cast_mul, mul_div_mul_left _ _ hg]
  rw [← h, ← Nat.cast_mul]
  exact arg_nat m _

theorem saw_move {b u : H m} {a g : ℕ} (hu : dot b u = (g:ZMod m)) (hm : g*a=m)
    (v : H m) (i : ℕ) (x : ℝ) :
    saw (theta b (v + shift u i) + x) = saw (theta b v + x + (i:ℝ)/a) := by
  rw [show theta b v + x + (i:ℝ)/a = (theta b v + (i:ℝ)/a)+x by ring]
  apply saw_period
  apply Period.add _ (Period.refl _)
  unfold theta
  rw [dot_move,hu]
  exact (((Period.refl _).add (step_period hm i)).trans (arg_add _ _)).symm

/-- Translate along one fibre. The other factor really is unchanged as a
    function of its residue, even if it is not periodic on the real line. -/
theorem one_move {b c u : H m} {a g : ℕ} (hu : dot b u = (g:ZMod m))
    (hz : dot c u = 0) (hm : g*a=m) (ha : 0 < a) (x : ℝ) (F : ℝ → ℝ) :
    (a:ℝ) * (∑ v : H m, saw (theta b v + x) * F (theta c v)) =
      ∑ v : H m, saw (a*(theta b v + x)) * F (theta c v) := by
  let G (v : H m) := saw (theta b v + x) * F (theta c v)
  have hs (i : ℕ) : ∑ v : H m, G (v + shift u i) = ∑ v : H m, G v :=
    Equiv.sum_comp (Equiv.addRight (shift u i)) G
  calc
    _ = ∑ _ ∈ range a, ∑ v : H m, G v := by rw [sum_const,card_range,nsmul_eq_mul]
    _ = ∑ i ∈ range a, ∑ v : H m, G (v + shift u i) :=
      sum_congr rfl fun i _ => (hs i).symm
    _ = _ := by
      rw [sum_comm]
      apply sum_congr rfl
      intro v _
      rw [← saw_grid ha, sum_mul]
      apply sum_congr rfl
      intro i _
      have keep : theta c (v + shift u i) = theta c v := by
        simp only [theta,dot_move,hz,zero_mul,add_zero]
      dsimp only [G]
      rw [keep, saw_move hu hm]

end LatinBetween
end
