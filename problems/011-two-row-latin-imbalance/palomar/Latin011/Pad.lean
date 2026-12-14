module

public import Latin011.Rectangle
public import Mathlib.Logic.Equiv.Fin.Rotate

@[expose] public section

open scoped BigOperators
open Finset LatinRectangle

namespace LatinTail

def appendPerm {n r : ℕ} (p : Equiv.Perm (Fin n)) (q : Equiv.Perm (Fin r)) :
    Equiv.Perm (Fin (n+r)) :=
  finSumFinEquiv.symm.trans ((Equiv.sumCongr p q).trans finSumFinEquiv)

@[simp] private theorem appendPerm_left {n r : ℕ} (p : Equiv.Perm (Fin n))
    (q : Equiv.Perm (Fin r)) (u : Fin n) :
    appendPerm p q (Fin.castAdd r u) = Fin.castAdd r (p u) := by
  simp [appendPerm, Equiv.sumCongr_apply]

@[simp] private theorem appendPerm_right {n r : ℕ} (p : Equiv.Perm (Fin n))
    (q : Equiv.Perm (Fin r)) (u : Fin r) :
    appendPerm p q (Fin.natAdd n u) = Fin.natAdd n (q u) := by
  simp [appendPerm, Equiv.sumCongr_apply]

private theorem rotate_ne {r : ℕ} (hr : 2 ≤ r) (u : Fin r) : finRotate r u ≠ u := by
  intro h
  have : NeZero r := ⟨by omega⟩
  have hv := congrArg Fin.val h
  rw [finRotate_apply, Fin.val_add, Fin.val_one', Nat.mod_eq_of_lt (by omega : 1 < r)] at hv
  by_cases hlt : u.val + 1 < r
  · rw [Nat.mod_eq_of_lt hlt] at hv
    omega
  · have he : u.val + 1 = r := by have := u.isLt; omega
    rw [he, Nat.mod_self] at hv
    omega

/-- Keep all original row positions and append identity and cyclic rows on the extra symbols. -/
def padRectangle {n r : ℕ} (L : Rectangle 2 n) (hr : 2 ≤ r) : Rectangle 2 (n+r) where
  pos i := appendPerm (L.pos i) (if i = 0 then Equiv.refl _ else finRotate r)
  distinctColumns := by
    intro u
    have hpair : appendPerm (L.pos 0) (Equiv.refl _) u ≠
        appendPerm (L.pos 1) (finRotate r) u := by
      obtain ⟨w,rfl⟩ := (finSumFinEquiv : Fin n ⊕ Fin r ≃ Fin (n+r)).surjective u
      cases w with
      | inl v =>
        simp only [finSumFinEquiv_apply_left, appendPerm_left, ne_eq]
        intro h
        have hv : (L.pos 0 v).val = (L.pos 1 v).val :=
          congrArg (fun z : Fin (n+r) => z.val) h
        have he : (0 : Fin 2) = 1 := L.distinctColumns v (Fin.ext hv)
        exact (by decide : (0 : Fin 2) ≠ 1) he
      | inr v =>
        simp only [finSumFinEquiv_apply_right, appendPerm_right, Equiv.refl_apply, ne_eq]
        intro h
        apply rotate_ne hr v
        apply Fin.ext
        have hh := congrArg Fin.val h
        simp only [Fin.val_natAdd] at hh
        omega
    intro i j h
    fin_cases i <;> fin_cases j
    · rfl
    · exact (hpair (by simpa using h)).elim
    · exact (hpair (by simpa using h.symm)).elim
    · rfl

@[simp] theorem padRectangle_pos_left {n r : ℕ} (L : Rectangle 2 n) (hr : 2 ≤ r)
    (i : Fin 2) (u : Fin n) :
    (padRectangle L hr).pos i (Fin.castAdd r u) = Fin.castAdd r (L.pos i u) := by
  exact appendPerm_left _ _ _

@[simp] theorem padRectangle_distance_left {n r : ℕ} (L : Rectangle 2 n) (hr : 2 ≤ r)
    (u v : Fin n) :
    distance (padRectangle L hr) (Fin.castAdd r u) (Fin.castAdd r v) = distance L u v := by
  simp [distance]

def pairCost {n : ℕ} (L : Rectangle 2 n) (u v : Fin n) : ℚ :=
  if u < v then |distance L u v - center 2 n| else 0

private theorem pairCost_le {n : ℕ} (L : Rectangle 2 n) (hn : 1 ≤ n) (u v : Fin n) :
    pairCost L u v ≤ 2*(n:ℚ) := by
  have bound (i : Fin 2) : |((L.pos i u).val : ℚ) - (L.pos i v).val| ≤ (n:ℚ) := by
    apply abs_le.mpr
    have hu : ((L.pos i u).val : ℚ) < n := by exact_mod_cast (L.pos i u).isLt
    have hv : ((L.pos i v).val : ℚ) < n := by exact_mod_cast (L.pos i v).isLt
    have h0u : (0:ℚ) ≤ (L.pos i u).val := by positivity
    have h0v : (0:ℚ) ≤ (L.pos i v).val := by positivity
    constructor <;> linarith
  have hdist : distance L u v ≤ 2*(n:ℚ) := by
    simp only [distance, Fin.sum_univ_two]
    linarith [bound 0,bound 1]
  have hdist0 : 0 ≤ distance L u v := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hcenter : center 2 n ≤ 2*(n:ℚ) := by
    unfold center
    have hh : (1:ℚ) ≤ n := by exact_mod_cast hn
    linarith
  have hcenter0 : 0 ≤ center 2 n := by unfold center; positivity
  unfold pairCost
  split
  · apply abs_le.mpr
    constructor <;> linarith
  · positivity

private theorem oldCost_le {n r : ℕ} (L : Rectangle 2 n) (hr : 2 ≤ r) (u v : Fin n) :
    pairCost (padRectangle L hr) (Fin.castAdd r u) (Fin.castAdd r v) ≤
      pairCost L u v + 2*(r:ℚ)/3 := by
  have hcenter : |center 2 n - center 2 (n+r)| = 2*(r:ℚ)/3 := by
    have he : center 2 n - center 2 (n+r) = -(2*(r:ℚ)/3) := by
      unfold center
      push_cast
      ring
    rw [he, abs_neg, abs_of_nonneg (by positivity)]
  unfold pairCost
  have hlt : Fin.castAdd r u < Fin.castAdd r v ↔ u < v := Iff.rfl
  rw [if_congr hlt rfl rfl, padRectangle_distance_left]
  split
  · exact (abs_sub_le (distance L u v) (center 2 n) (center 2 (n+r))).trans_eq (by rw [hcenter])
  · have hp : 0 ≤ 2*(r:ℚ)/3 := by positivity
    simpa using hp

/-- Appending a bounded-size cyclic derangement incurs a quadratic excess. -/
theorem padRectangle_bound {n r : ℕ} (L : Rectangle 2 n) (hr : 2 ≤ r) (hr19 : r ≤ 19) :
    imbalance (padRectangle L hr) ≤ imbalance L + 51*((n+r : ℕ):ℚ)^2 := by
  let N : ℚ := (n+r : ℕ)
  let P := padRectangle L hr
  have hN : 1 ≤ n+r := by omega
  have old :
      (∑ u : Fin n, ∑ v : Fin n, pairCost P (Fin.castAdd r u) (Fin.castAdd r v)) ≤
        imbalance L + (n:ℚ)^2*(2*(r:ℚ)/3) := by
    calc
      _ ≤ ∑ u : Fin n, ∑ v : Fin n, (pairCost L u v + 2*(r:ℚ)/3) :=
        sum_le_sum fun u _ => sum_le_sum fun v _ => oldCost_le L hr u v
      _ = _ := by
        simp only [sum_add_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
        change imbalance L + (n:ℚ)*((n:ℚ)*(2*(r:ℚ)/3)) = _
        ring
  have cross :
      (∑ u : Fin n, ∑ v : Fin r, pairCost P (Fin.castAdd r u) (Fin.natAdd n v)) ≤
        (n:ℚ)*(r:ℚ)*(2*N) := by
    calc
      _ ≤ ∑ _ : Fin n, ∑ _ : Fin r, 2*N :=
        sum_le_sum fun u _ => sum_le_sum fun v _ => pairCost_le P hN _ _
      _ = _ := by simp [nsmul_eq_mul]; ring
  have desc (u : Fin r) (v : Fin n) : pairCost P (Fin.natAdd n u) (Fin.castAdd r v) = 0 := by
    unfold pairCost
    apply ite_eq_right
    change ¬ n+u.val < v.val
    have hv := v.isLt
    omega
  have tail :
      (∑ u : Fin r, ∑ v : Fin r, pairCost P (Fin.natAdd n u) (Fin.natAdd n v)) ≤
        (r:ℚ)^2*(2*N) := by
    calc
      _ ≤ ∑ _ : Fin r, ∑ _ : Fin r, 2*N :=
        sum_le_sum fun u _ => sum_le_sum fun v _ => pairCost_le P hN _ _
      _ = _ := by simp [nsmul_eq_mul]; ring
  change (∑ u : Fin (n+r), ∑ v : Fin (n+r), pairCost P u v) ≤ _
  rw [Fin.sum_univ_add]
  simp_rw [Fin.sum_univ_add]
  rw [sum_add_distrib,sum_add_distrib]
  simp only [desc,sum_const_zero,zero_add]
  have hc : N=(n:ℚ)+r := by dsimp [N]; push_cast; rfl
  have hs : (n:ℚ)^2 ≤ N^2 := by
    rw [hc]
    gcongr
    exact le_add_of_nonneg_right (by positivity)
  have hrq : (r:ℚ) ≤ 19 := by exact_mod_cast hr19
  have hrmul := mul_le_mul_of_nonneg_right hrq (sq_nonneg N)
  change _ ≤ imbalance L + 51*N^2
  calc
    _ ≤ (imbalance L + (n:ℚ)^2*(2*(r:ℚ)/3)) +
      (n:ℚ)*(r:ℚ)*(2*N) + (r:ℚ)^2*(2*N) := add_le_add (add_le_add old cross) tail
    _ = imbalance L + (n:ℚ)^2*(2*(r:ℚ)/3) + 2*(r:ℚ)*N^2 := by rw [hc]; ring
    _ ≤ imbalance L + N^2*(2*(r:ℚ)/3) + 2*(r:ℚ)*N^2 := by gcongr
    _ = imbalance L + (8/3:ℚ)*((r:ℚ)*N^2) := by ring
    _ ≤ imbalance L + (8/3:ℚ)*(19*N^2) := by gcongr
    _ ≤ imbalance L + 51*N^2 := by linarith only [sq_nonneg N]

theorem exists_padding {n r : ℕ} (L : Rectangle 2 n) (hr : 2 ≤ r) (hr19 : r ≤ 19) :
    ∃ L' : Rectangle 2 (n+r), imbalance L' ≤ imbalance L + 51*((n+r : ℕ):ℚ)^2 :=
  ⟨padRectangle L hr, padRectangle_bound L hr hr19⟩

end LatinTail
