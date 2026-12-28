module

public import Lemma039.Factor

@[expose] public section

open Finset
namespace LatinGrid
variable {k n : ℕ}

/-- The sign is always taken in the old physical order. -/
def bill (P : Layout k n) (D : Fin k → Fin n → ℚ) : ℚ :=
  ∑ x, ∑ y, |∑ i, (if P i x < P i y then (-1:ℚ) else 1) * D i x|

theorem bill_nonneg (P : Layout k n) (D : Fin k → Fin n → ℚ) : 0 ≤ bill P D := by
  unfold bill
  exact sum_nonneg fun _ _ => sum_nonneg fun _ _ => abs_nonneg _

theorem bill_add (P : Layout k n) (D E : Fin k → Fin n → ℚ) :
    bill P (fun i x => D i x + E i x) ≤ bill P D + bill P E := by
  unfold bill
  rw [← sum_add_distrib]
  apply sum_le_sum
  intro x _
  rw [← sum_add_distrib]
  apply sum_le_sum
  intro y _
  simp only [mul_add, sum_add_distrib]
  exact abs_add_le _ _

/-- The two endpoint signs are opposite away from the diagonal.
The near term pays for the diagonal too, so this needs no distinctness. -/
theorem bill_row (w : ℕ) (p q r s : Fin n)
    (hr : |(r.val:ℚ) - p.val| ≤ 4*w) (hs : |(s.val:ℚ) - q.val| ≤ 4*w) :
    |(|(r.val:ℚ) - s.val| - |(p.val:ℚ) - q.val|) -
      ((if p < q then (-1:ℚ) else 1) * ((r.val:ℚ) - p.val) +
       (if q < p then (-1:ℚ) else 1) * ((s.val:ℚ) - q.val))| ≤
      16*(w:ℚ)*near (4*w) p q := by
  by_cases h : q.val ≤ p.val + 2*(4*w) ∧ p.val ≤ q.val + 2*(4*w)
  · rw [near,ite_eq_left h,mul_one]
    have signabs (a b : Fin n) (z : ℚ) :
        |(if a < b then (-1:ℚ) else 1) * z| = |z| := by
      rw [abs_mul]
      split <;> simp
    refine (abs_sub _ _).trans ?_
    refine le_trans ?_ (show 4*(w:ℚ)+4*w+(4*w+4*w) ≤ 16*w by linarith)
    apply add_le_add
    · refine (abs_abs_sub_abs_le _ _).trans ?_
      rw [sub_sub_sub_comm]
      exact (abs_sub _ _).trans (add_le_add hr hs)
    · refine (abs_add_le _ _).trans ?_
      rw [signabs,signabs]
      exact add_le_add hr hs
  · rw [near,ite_eq_right h,mul_zero]
    rcases (show p.val + 2*(4*w) < q.val ∨ q.val + 2*(4*w) < p.val by omega) with l|l
    · have hp : p < q := by omega
      have hq : (p.val:ℚ) ≤ q.val := Nat.cast_le.mpr (by omega)
      have gap : (p.val:ℚ) + 2*(4*w) < q.val := by exact_mod_cast l
      have ht : (r.val:ℚ) ≤ s.val := by linarith only [gap,(abs_le.mp hr).2,(abs_le.mp hs).1]
      rw [ite_eq_left hp,ite_eq_right (not_lt_of_ge hp.le),
        abs_of_nonpos (sub_nonpos.mpr ht),abs_of_nonpos (sub_nonpos.mpr hq)]
      apply abs_le.mpr
      constructor <;> linarith
    · have hp : q < p := by omega
      have hq : (q.val:ℚ) ≤ p.val := Nat.cast_le.mpr (by omega)
      have gap : (q.val:ℚ) + 2*(4*w) < p.val := by exact_mod_cast l
      have ht : (s.val:ℚ) ≤ r.val := by linarith only [gap,(abs_le.mp hs).2,(abs_le.mp hr).1]
      rw [ite_eq_right (not_lt_of_ge hp.le),ite_eq_left hp,
        abs_of_nonneg (sub_nonneg.mpr ht),abs_of_nonneg (sub_nonneg.mpr hq)]
      apply abs_le.mpr
      constructor <;> linarith

theorem bill_near (P : Layout k n) (w : ℕ) (hw : 1 ≤ w) :
    (∑ x, ∑ y, ∑ i, 16*(w:ℚ)*near (4*w) (P i x) (P i y)) ≤ 272*(k:ℚ)*n*w^2 := by
  have one (x : Fin n) (i : Fin k) :
      (∑ y, 16*(w:ℚ)*near (4*w) (P i x) (P i y)) ≤ 272*(w:ℚ)^2 := by
    rw [← mul_sum,Equiv.sum_comp (P i) (near (4*w) (P i x))]
    have h := near_count (4*w) (P i x)
    push_cast at h
    have hw' : 1 ≤ (w:ℚ) := by exact_mod_cast hw
    calc
      _ ≤ 16*(w:ℚ)*(17*w) :=
        mul_le_mul_of_nonneg_left (by linarith only [h,hw']) (by positivity)
      _ = _ := by ring
  have hx (x : Fin n) :
      (∑ y, ∑ i, 16*(w:ℚ)*near (4*w) (P i x) (P i y)) ≤
        ∑ _i : Fin k, 272*(w:ℚ)^2 := by
    rw [sum_comm]
    exact sum_le_sum fun i _ => one x i
  refine (sum_le_sum (s:=univ) fun x _ => hx x).trans_eq ?_
  simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  ring

theorem bill_growth (P Q : Layout k n) (w : ℕ) (hw : 1 ≤ w)
    (h : ∀ i x, |((Q i x).val:ℚ) - (P i x).val| ≤ 4*w) :
    raw Q ≤ raw P + 136*(k:ℚ)*n*w^2 +
      bill P (fun i x => ((Q i x).val:ℚ) - (P i x).val) := by
  let D (i : Fin k) (x : Fin n) := ((Q i x).val:ℚ) - (P i x).val
  let F (x y : Fin n) := |∑ i, (if P i x < P i y then (-1:ℚ) else 1) * D i x|
  let G (x y : Fin n) := ∑ i, 16*(w:ℚ)*near (4*w) (P i x) (P i y)
  have reduce (r a b t : ℚ) (ht : |r - (a+b)| ≤ t) : |r| ≤ t + (|a|+|b|) := by
    have ht' := abs_triangle r (a+b) 0
    simp only [sub_zero] at ht'
    exact ht'.trans (add_le_add ht (abs_add_le _ _))
  have pair (x y : Fin n) :
      |rowDist Q x y - rowDist P x y| ≤ G x y + (F x y + F y x) := by
    unfold F
    apply reduce
    unfold rowDist
    rw [← sum_sub_distrib,← sum_add_distrib,← sum_sub_distrib]
    refine (abs_sum_le_sum_abs _ _).trans ?_
    exact sum_le_sum fun i _ =>
      bill_row w (P i x) (P i y) (Q i x) (Q i y) (h i x) (h i y)
  have hp := sum_le_sum (s:=univ) fun x _ => sum_le_sum (s:=univ) fun y _ => pair x y
  simp only [sum_add_distrib] at hp
  rw [sum_comm (f := fun x y => F y x)] at hp
  have hg : (∑ x, ∑ y, G x y) ≤ 272*(k:ℚ)*n*w^2 := bill_near P w hw
  have hf : (∑ x, ∑ y, F x y) = bill P (fun i x => ((Q i x).val:ℚ) - (P i x).val) := rfl
  rw [hf] at hp
  linarith only [hp,hg,raw_growth P Q]

/-- Y is arbitrary. Only P and Q must be actual layouts. -/
theorem raw_bill (P Q : Layout k n) (Y : Fin k → Fin n → ℚ) (w : ℕ) (hw : 1 ≤ w)
    (h : ∀ i x, |((Q i x).val:ℚ) - (P i x).val| ≤ 4*w) :
    raw Q ≤ raw P + 136*(k:ℚ)*n*w^2 +
      bill P (fun i x => Y i x - (P i x).val) +
      bill P (fun i x => ((Q i x).val:ℚ) - Y i x) := by
  have hb := bill_add P (fun i x => Y i x - (P i x).val)
    (fun i x => ((Q i x).val:ℚ) - Y i x)
  have step (i : Fin k) (x : Fin n) :
      Y i x - (P i x).val + (((Q i x).val:ℚ) - Y i x) =
        ((Q i x).val:ℚ) - (P i x).val := by ring
  simp only [step] at hb
  linarith only [bill_growth P Q w hw h,hb]

theorem raw_bill_twice (P Q : Layout k n) (Y : Fin k → Fin n → ℚ) (w : ℕ) (hw : 1 ≤ w)
    (h : ∀ i x, |((Q i x).val:ℚ) - (P i x).val| ≤ 4*w) :
    raw Q ≤ raw P + 136*(k:ℚ)*n*w^2 +
      2*bill P (fun i x => Y i x - (P i x).val) +
      2*bill P (fun i x => ((Q i x).val:ℚ) - Y i x) := by
  linarith only [raw_bill P Q Y w hw h,
    bill_nonneg P (fun i x => Y i x - (P i x).val),
    bill_nonneg P (fun i x => ((Q i x).val:ℚ) - Y i x)]

end LatinGrid
