module

public import Lemma039.RankError

@[expose] public section

open Finset
namespace LatinGrid
variable {m n : ℕ} [NeZero m]

abbrev Rows (ι : Type) (n : ℕ) := ι → Equiv.Perm (Fin n)

def rowDist {ι : Type} [Fintype ι] (P : Rows ι n) (x y : Fin n) : ℚ :=
  ∑ j, |((P j x).val:ℚ) - (P j y).val|

def orient (x y : Fin n) (p q : Route m) (j : ZMod m) : ℚ :=
  if tier p j < tier q j + tie y x then -1 else 1

omit [NeZero m] in
theorem oriented (x y : Fin n) (p q : Route m) (j : ZMod m) :
    |orient x y p q j| ≤ 1 := by unfold orient; split <;> norm_num

omit [NeZero m] in
theorem exact_row (x y : Fin n) (f : Draw m n) (j : ZMod m) :
    |((placed f j x).val:ℚ) - (placed f j y).val| =
      n / (m:ℚ) * |(tier (f x) j:ℚ) - tier (f y) j| +
      orient x y (f x) (f y) j * ((placed f j x).val - n / (m:ℚ) * tier (f x) j) -
      orient x y (f x) (f y) j * ((placed f j y).val - n / (m:ℚ) * tier (f y) j) := by
  let r (z : Fin n) := tier (f z) j
  unfold orient
  split
  next h =>
    have hs : (placed f j x).val ≤ (placed f j y).val := (sorted_lt (r:=r) h).le
    have ht : tier (f x) j ≤ tier (f y) j := by unfold tie at h; split at h <;> omega
    rw [abs_of_nonpos (sub_nonpos.mpr (Nat.cast_le.mpr hs)),
        abs_of_nonpos (sub_nonpos.mpr (Nat.cast_le.mpr ht))]
    ring
  next h =>
    have hs : (placed f j y).val ≤ (placed f j x).val := by
      rcases (not_lt.mp ((key_lt (r:=r)).not.mpr h)).eq_or_lt with he|hl
      · rw [key_inj r he]
      · exact (earlier_lt hl).le
    have ht : tier (f y) j ≤ tier (f x) j := by omega
    rw [abs_of_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr hs)),
        abs_of_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr ht))]
    ring

theorem exact_distance (x y : Fin n) (f : Draw m n) :
    rowDist (placed f) x y = idealDistance n (f x) (f y) +
      signedError x (orient x y (f x) (f y)) f -
      signedError y (orient x y (f x) (f y)) f := by
  simp only [rowDist,exact_row, sum_sub_distrib,sum_add_distrib,← mul_sum,
    idealDistance,tierGap,signedError]

theorem conditioned_distance {x y : Fin n} (hxy : x ≠ y)
    (a b : Route m) (hm : sigma m ≤ 4) :
    avg (fun g => |rowDist (placed (patch x y a b g)) x y - distanceTarget m n|) ≤
    |idealDistance n a b - distanceTarget m n| + 2*(4*n+5*m) := by
  have hx (g : Draw m n) : patch x y a b g x = a := Function.update_self ..
  have hy (g : Draw m n) : patch x y a b g y = b := by
    rw [patch, Function.update_of_ne hxy.symm,Function.update_self]
  let c := orient x y a b
  have h (g : Draw m n) :
      |rowDist (placed (patch x y a b g)) x y - distanceTarget m n| ≤
        |idealDistance n a b - distanceTarget m n| +
        |signedError x c (patch x y a b g)| + |signedError y c (patch x y a b g)| := by
    rw [exact_distance,hx,hy]
    have aux (i r s d : ℚ) : |i+r-s-d| ≤ |i-d|+|r|+|s| := by
      rw [show i+r-s-d = (i-d+r)-s by ring]
      exact (abs_sub _ _).trans (add_le_add_left (abs_add_le _ _) _)
    exact aux _ _ _ _
  refine (ave_mono h).trans ?_
  rw [ave_add,ave_add,ave_const,two_mul,add_assoc]
  exact add_le_add_right (add_le_add (patch_cost x a (oriented x y a b) hm hx)
    (patch_cost y b (oriented x y a b) hm hy)) _

theorem group_cost {x y : Fin n} (hxy : x ≠ y) (hm : sigma m ≤ 4) (hmn : m ≤ n) :
    avg (fun f : Draw m n => |rowDist (placed f) x y - distanceTarget m n|) ≤
    32*n+10*m := by
  rw [resample_two x y]
  apply ave_le
  intro a
  refine (ave_mono fun b => conditioned_distance hxy a b hm).trans ?_
  rw [ave_add,ave_const]
  linarith only [ideal_condition hm hmn a]

end LatinGrid
