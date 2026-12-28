module

public import Lemma039.LatinShortIdentity
public import Lemma039.LatinRepairReference

@[expose] public section

/-! Use ordered pairs to avoid making the name order significant. No survival
probability is inserted for the chosen set. -/
open Finset LatinGrid
noncomputable section
namespace LatinShort
variable {N n k : ℕ} {D : Finset (Fin N)}

theorem kept_sum_le {α : Type} [AddCommMonoid α] [PartialOrder α] [IsOrderedAddMonoid α]
    (e : Enum D n) (f : Fin N → α) (hf : ∀ x, 0 ≤ f x) :
    ∑ x, f (label e x) ≤ ∑ x, f x :=
  (le_add_of_nonneg_right (sum_nonneg (s:=D) (fun z _ => hf z))).trans_eq (partition_sum e f)

theorem kept_pairs_le {α : Type} [AddCommMonoid α] [PartialOrder α] [IsOrderedAddMonoid α]
    (e : Enum D n) (f : Fin N → Fin N → α) (hf : ∀ x y, 0 ≤ f x y) :
    ∑ x, ∑ y, f (label e x) (label e y) ≤ ∑ x, ∑ y, f x y := by
  refine (sum_le_sum fun x _ => kept_sum_le e (f (label e x)) (hf _)).trans ?_
  exact kept_sum_le e (fun x => ∑ y, f x y) (fun x => sum_nonneg fun y _ => hf x y)

def pairTerm (P : Layout k N) (x y : Fin N) : ℚ :=
  if x = y then 0 else |rowDist P x y - distanceTarget k N|

theorem pair_bound (P : Layout k N) (e : Enum D n) (x y : Fin n) :
    3 * pairTerm (shrink P e) x y ≤
      n / (N:ℚ) * (3 * pairTerm P (label e x) (label e y)) +
        |residual P D (label e x) (label e y)| := by
  by_cases h : x = y
  · subst y
    simp [pairTerm]
  have r := congrArg abs (identity P e h)
  unfold pairTerm
  rw [ite_eq_right h, ite_eq_right ((label_inj e).ne h)]
  have z : 0 ≤ (n:ℚ)/N := by positivity
  have three : |(3:ℚ)| = 3 := abs_of_pos (by norm_num)
  have a := r.trans_le (abs_sub _ _)
  rwa [abs_mul, three, abs_mul, abs_of_nonneg z, abs_mul, three] at a

theorem raw_bound (P : Layout k N) (e : Enum D n) :
    6 * raw (shrink P e) ≤ n / (N:ℚ) * (6 * raw P) +
      ∑ x, ∑ y, |residual P D (label e x) (label e y)| := by
  have h : ∑ x, ∑ y, pairTerm P (label e x) (label e y) ≤ 2 * raw P := by
    rw [raw_twice]
    exact kept_pairs_le e (pairTerm P) (fun x y => by unfold pairTerm; split <;> positivity)
  have j := sum_le_sum (s:=univ) (fun x _ =>
    sum_le_sum (s:=univ) (fun y _ => pair_bound P e x y))
  simp only [sum_add_distrib, ← mul_sum] at j
  have a := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h
    (by norm_num : (0:ℚ) ≤ 3)) (by positivity : 0 ≤ n / (N:ℚ))
  have b : 2 * raw (shrink P e) = ∑ x, ∑ y, pairTerm (shrink P e) x y :=
    raw_twice (shrink P e)
  linarith only [a,b,j]

end LatinShort
end
