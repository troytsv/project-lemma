module

public import Lemma036.Physical
public import Mathlib.Data.Fin.VecNotation

@[expose] public section

namespace LatinGrid

def textRow (i : Fin 2) : Fin 10 → Fin 10 :=
  if i = 0 then ![0,2,4,6,8,9,7,5,3,1] else ![1,3,5,7,9,8,6,4,2,0]

def locate (i : Fin 2) : Fin 10 → Fin 10 :=
  if i = 0 then ![0,9,1,8,2,7,3,6,4,5] else ![9,0,8,1,7,2,6,3,5,4]

theorem locate_read : (∀ i j, locate i (textRow i j) = j) ∧
    (∀ i x, textRow i (locate i x) = x) ∧
    (∀ j i l, textRow i j = textRow l j → i = l) ∧
    (∀ x i l, locate i x = locate l x → i = l) := by decide

def displayed (i : Fin 2) : Equiv.Perm (Fin 10) :=
  ⟨textRow i,locate i,locate_read.1 i,locate_read.2.1 i⟩

def exampleTable : LatinRectangle.Rectangle 2 10 where
  pos := fun i => (displayed i).symm
  distinctColumns := fun x _ _ he => locate_read.2.2.2 x _ _ he

def lengthN (x y : ℕ) := (x-y)+(y-x)

theorem length_cast (x y : ℕ) : (lengthN x y:ℚ) = |(x:ℚ)-y| := by
  unfold lengthN
  rcases le_total x y with h|h
  · rw [Nat.sub_eq_zero_of_le h,zero_add,Nat.cast_sub h,
        abs_of_nonpos (sub_nonpos.mpr (Nat.cast_le.mpr h)),neg_sub]
  · rw [Nat.sub_eq_zero_of_le h,add_zero,Nat.cast_sub h,
        abs_of_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr h))]

def threeN {k n : ℕ} (P : Layout k n) : ℕ :=
  ∑ x, ∑ y, if x < y then lengthN
    (3 * ∑ i, lengthN (P i x).val (P i y).val) (k*(n+1)) else 0

theorem three_cast {k n : ℕ} (P : Layout k n) : (threeN P:ℚ) = 3*raw P := by
  rw [threeN,raw,Nat.cast_sum,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro x _
  rw [Nat.cast_sum,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro y _
  split
  · rw [length_cast,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_mul,Nat.cast_add,Nat.cast_one,
        Nat.cast_sum]
    simp_rw [length_cast]
    have e (z : ℚ) : 3*|z| = |3*z| := by rw [abs_mul, abs_of_nonneg (by decide : (0:ℚ) ≤ 3)]
    rw [e,rowDist,distanceTarget]
    congr 1
    ring
  · simp

/-- Both readings are Latin. Using displayed entries as positions changes the score. -/
theorem display_score :
    3 * LatinRectangle.imbalance exampleTable = 504 ∧ 3 * raw displayed = 480 := by
  have h : threeN exampleTable.pos = 504 ∧ threeN displayed = 480 := by decide
  change 3 * raw exampleTable.pos = 504 ∧ _
  rw [← three_cast,← three_cast,h.1,h.2]
  norm_num

end LatinGrid
