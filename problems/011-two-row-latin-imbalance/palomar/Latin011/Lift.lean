module

public import Latin011.Rectangle
public import Mathlib.Logic.Equiv.Fin.Basic

@[expose] public section

open scoped BigOperators
namespace LatinLift
open LatinRectangle

def perm9 : Equiv.Perm (Fin 9) where
  toFun := ![6,1,8,3,4,5,0,7,2]
  invFun := ![6,1,8,3,4,5,0,7,2]
  left_inv := by decide
  right_inv := by decide

def rawDist (q : ℕ) (i j : Fin 9) (x y : Fin q) : ℚ :=
  |(i.val:ℚ)*q+x.val-((j.val:ℚ)*q+y.val)| +
  |((perm9 i).val:ℚ)*q+x.val-(((perm9 j).val:ℚ)*q+y.val)|

def rawOrdered (q : ℕ) : ℚ :=
  ∑ i, ∑ j, ∑ x, ∑ y, |rawDist q i j x y - 6*q|

def flipOffset {m : ℕ} (x : Fin (2*m)) : Fin (2*m) :=
  if h : x.val % 2 = 0 then ⟨x.val + 1, by have := x.isLt; omega⟩
  else ⟨x.val - 1, by have := x.isLt; omega⟩

theorem flip_involutive (m : ℕ) : Function.Involutive (@flipOffset m) := by
    intro x
    apply Fin.eq_of_val_eq
    by_cases h : x.val % 2 = 0
    · have h' : (x.val + 1) % 2 ≠ 0 := by omega
      simp [flipOffset, h, h']
    · have h' : (x.val - 1) % 2 = 0 := by omega
      have hp : 0 < x.val := by omega
      simp [flipOffset, h, h', Nat.sub_add_cancel hp]

def offsetPerm (m : ℕ) : Equiv.Perm (Fin (2*m)) where
  toFun := flipOffset
  invFun := flipOffset
  left_inv := flip_involutive m
  right_inv := flip_involutive m

theorem flip_ne {m : ℕ} (x : Fin (2*m)) : offsetPerm m x ≠ x := by
  intro h
  have hv := congrArg Fin.val h
  change (flipOffset x).val = x.val at hv
  by_cases h' : x.val % 2 = 0
  · simp [flipOffset, h'] at hv
  · simp [flipOffset, h'] at hv
    omega

private theorem flip_bound {m : ℕ} (x : Fin (2*m)) :
    |((offsetPerm m x).val : ℚ) - x.val| ≤ 1 := by
  change |((flipOffset x).val : ℚ) - x.val| ≤ 1
  by_cases h : x.val % 2 = 0
  · simp [flipOffset, h]
  · have hp : 1 ≤ x.val := by omega
    simp [flipOffset, h, Nat.cast_sub hp]

abbrev rank (q : ℕ) := @finProdFinEquiv 9 q

def row2 (m : ℕ) : Equiv.Perm (Fin (9*(2*m))) :=
  (rank (2*m)).symm.trans ((perm9.prodCongr (offsetPerm m)).trans (rank (2*m)))

def witness (m : ℕ) : Rectangle 2 (9*(2*m)) where
  pos := ![Equiv.refl _, row2 m]
  distinctColumns := by
    intro u a b h
    have hn : row2 m u ≠ u := by
      intro hu
      let p := (rank (2*m)).symm u
      have he : rank (2*m) (perm9 p.1, offsetPerm m p.2) = rank (2*m) p := by
        rw [(rank (2*m)).apply_symm_apply]
        exact hu
      exact flip_ne p.2 (congrArg Prod.snd ((rank (2*m)).injective he))
    fin_cases a <;> fin_cases b
    · rfl
    · exact False.elim (hn h.symm)
    · exact False.elim (hn h)
    · rfl

private theorem rank_val {q : ℕ} (i : Fin 9) (x : Fin q) :
    ((rank q (i,x)).val:ℚ) = (i.val:ℚ)*q+x.val := by
  change ((x.val + q*i.val : ℕ):ℚ) = _
  push_cast
  ring

private theorem dist_bound (m : ℕ) (i j : Fin 9) (x y : Fin (2*m)) :
    |distance (witness m) (rank (2*m) (i,x)) (rank (2*m) (j,y)) -
      rawDist (2*m) i j x y| ≤ 2 := by
  let q : ℚ := (2*m : ℕ)
  let a : ℚ := ((perm9 i).val:ℚ)*q
  let b : ℚ := ((perm9 j).val:ℚ)*q
  have shift :
      |(a + (offsetPerm m x).val - (b + (offsetPerm m y).val)) -
       (a + x.val - (b + y.val))| ≤ 2 := by
    rw [show (a + (offsetPerm m x).val - (b + (offsetPerm m y).val)) -
        (a + x.val - (b + y.val)) =
        (((offsetPerm m x).val : ℚ)-x.val) - (((offsetPerm m y).val : ℚ)-y.val) by ring]
    exact (abs_sub _ _).trans (by linarith [flip_bound x, flip_bound y])
  have h := (abs_abs_sub_abs_le_abs_sub
    (a + (offsetPerm m x).val - (b + (offsetPerm m y).val))
    (a + x.val - (b + y.val))).trans shift
  have row_rank (i : Fin 9) (x : Fin (2*m)) :
      row2 m (rank (2*m) (i,x)) = rank (2*m) (perm9 i, offsetPerm m x) := by
    simp [row2]
  have dist_eq :
      distance (witness m) (rank (2*m) (i,x)) (rank (2*m) (j,y)) =
      |(i.val:ℚ)*q+x.val-((j.val:ℚ)*q+y.val)| +
      |a + (offsetPerm m x).val - (b + (offsetPerm m y).val)| := by
    rw [distance, Fin.sum_univ_two]
    change |((rank (2*m) (i,x)).val:ℚ) - (rank (2*m) (j,y)).val|+
      |((row2 m (rank (2*m) (i,x))).val:ℚ) - (row2 m (rank (2*m) (j,y))).val| = _
    rw [row_rank, row_rank, rank_val, rank_val, rank_val, rank_val]
  rw [dist_eq, rawDist]
  change |(_ + _) - (_ + |a + x.val - (b + y.val)|)| ≤ 2
  rwa [add_sub_add_left_eq_sub]

private theorem ordered_ge {n : ℕ} (L : Rectangle 2 n) :
    2*imbalance L ≤ ∑ u, ∑ v, |distance L u v - center 2 n| := by
  let f := fun u v => |distance L u v - center 2 n|
  have h (u v : Fin n) :
      (if u < v then f u v else 0) + (if v < u then f v u else 0) ≤ f u v := by
    rcases lt_trichotomy u v with h | rfl | h
    · simp [h, not_lt_of_ge h.le]
    · simp [f]
    · simp [h, not_lt_of_ge h.le, f, distance_symm L v u]
  calc
    _ = ∑ u, ∑ v, ((if u < v then f u v else 0) + (if v < u then f v u else 0)) := by
      simp_rw [Finset.sum_add_distrib]
      rw [Finset.sum_comm (f := fun u v : Fin n => if v < u then f v u else 0)]
      unfold imbalance f
      ring
    _ ≤ _ := Finset.sum_le_sum (fun u _ => Finset.sum_le_sum (fun v _ => h u v))

theorem lift_bound (m : ℕ) :
    ∃ L : Rectangle 2 (9*(2*m)),
      2*imbalance L ≤ rawOrdered (2*m) + 3*((9*(2*m):ℕ):ℚ)^2 := by
  let n : ℕ := 9*(2*m)
  let L := witness m
  refine ⟨L, (ordered_ge L).trans ?_⟩
  let e := rank (2*m)
  have hcenter : center 2 n = 6 * ((2*m:ℕ):ℚ) + 2/3 := by
    simp [center, n]
    ring
  have point (p q : Fin 9 × Fin (2*m)) :
      |distance L (e p) (e q) - center 2 n| ≤
        |rawDist (2*m) p.1 q.1 p.2 q.2 - 6 * (2*m:ℕ)| + 3 := by
    have h1 := dist_bound m p.1 q.1 p.2 q.2
    change |distance L (e p) (e q) - rawDist (2*m) p.1 q.1 p.2 q.2| ≤ 2 at h1
    rw [hcenter, show distance L (e p) (e q) - (6 * ((2*m:ℕ):ℚ) + 2/3) =
      (rawDist (2*m) p.1 q.1 p.2 q.2 - 6 * ((2*m:ℕ):ℚ)) +
      (distance L (e p) (e q) - rawDist (2*m) p.1 q.1 p.2 q.2) - 2/3 by ring]
    refine (abs_sub _ _).trans ?_
    have h2 := abs_add_le
      (rawDist (2*m) p.1 q.1 p.2 q.2 - 6 * ((2*m:ℕ):ℚ))
      (distance L (e p) (e q) - rawDist (2*m) p.1 q.1 p.2 q.2)
    norm_num at *
    linarith
  have h := Finset.sum_le_sum (s := Finset.univ) (fun p _ =>
    Finset.sum_le_sum (s := Finset.univ) (fun q _ => point p q))
  have reindex :
      (∑ p, ∑ q, |distance L (e p) (e q) - center 2 n|) =
      ∑ u, ∑ v, |distance L u v - center 2 n| := by
    calc
      _ = ∑ p, ∑ v, |distance L (e p) v - center 2 n| :=
        Finset.sum_congr rfl (fun p _ => e.sum_comp (fun v => |distance L (e p) v - center 2 n|))
      _ = _ := e.sum_comp (fun u => ∑ v, |distance L u v - center 2 n|)
  rw [reindex] at h
  simp_rw [Finset.sum_add_distrib] at h
  have rawReindex :
      (∑ p : Fin 9 × Fin (2*m), ∑ q : Fin 9 × Fin (2*m),
        |rawDist (2*m) p.1 q.1 p.2 q.2 - 6 * (2*m:ℕ)|) = rawOrdered (2*m) := by
    simp [Fintype.sum_prod_type, rawOrdered]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_comm
  rw [rawReindex] at h
  convert h using 1
  simp [Finset.sum_const]
  ring

end LatinLift
