module

public import Lemma039.Subset

@[expose] public section

open Finset
namespace LatinGrid
variable {n m : ℕ} [NeZero m]

noncomputable def loc (x : Fin n) (p : Route m) (g : Draw m n) (j : ZMod m) :=
  (placed (Function.update g x p) j x).val

def locus (x : Fin n) (p : Route m) (j : ZMod m) : ℚ :=
  (((n:ℚ) - 1) * tier p j + ∑ z ∈ univ.erase x, (tie x z:ℚ)) / m

omit [NeZero m] in
theorem loc_eq (x : Fin n) (p : Route m) (g : Draw m n) (j : ZMod m) :
    (loc x p g j:ℚ) = ∑ z ∈ univ.erase x, rankBit x p j z (g z) := by
  rw [loc,placed,sorted_val,← sum_erase_add _ _ (mem_univ x)]
  simp only [Function.update_self]
  have he : tie x x = 0 := by simp [tie]
  rw [he,add_zero,ite_eq_right (lt_irrefl _),add_zero]
  refine sum_congr rfl fun z hz => ?_
  rw [Function.update_of_ne (mem_erase.mp hz).1]
  rfl

theorem loc_mean (x : Fin n) (p : Route m) (j : ZMod m) :
    avg (fun g : Draw m n => (loc x p g j:ℚ)) = locus x p j := by
  simp only [loc_eq,ave_sum]
  have e (z : Fin n) : avg (fun g : Draw m n => rankBit x p j z (g z)) =
      ((tier p j:ℚ)+tie x z)/m := by rw [ave_at,bit_mean]
  simp_rw [e]
  rw [← sum_divide,sum_add_distrib,sum_const,card_erase_of_mem (mem_univ x),
    card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_sub (Fin.pos x), Nat.cast_one]
  rfl

def cross (x : Fin n) (p : Route m) (E : Finset (ZMod m)) (z : Fin n) (q : Route m) : ℕ :=
  if z = x then 0 else (E.filter fun j => tier q j < tier p j + tie x z).card

omit [NeZero m] in
theorem cross_bound (x : Fin n) (p : Route m) (E : Finset (ZMod m)) (z : Fin n) (q : Route m) :
    cross x p E z q ≤ E.card := by
  unfold cross
  split
  · exact Nat.zero_le _
  · exact card_filter_le _ _

omit [NeZero m] in
theorem cross_cast (x : Fin n) (p : Route m) (E : Finset (ZMod m)) {z : Fin n}
    (hz : z ≠ x) (q : Route m) :
    (cross x p E z q:ℚ) = ∑ j ∈ E, rankBit x p j z q := by
  simp only [cross,ite_eq_right hz,rankBit,sum_boole]

omit [NeZero m] in
theorem cross_total (x : Fin n) (p : Route m) (E : Finset (ZMod m)) (g : Draw m n) :
    (ntotal (cross x p E) g:ℚ) = ∑ j ∈ E, (loc x p g j:ℚ) := by
  rw [ntotal,Nat.cast_sum,← sum_erase_add _ _ (mem_univ x)]
  simp only [show cross x p E x (g x) = 0 by simp [cross],Nat.cast_zero,add_zero,loc_eq]
  rw [sum_comm (s:=E)]
  exact sum_congr rfl fun _ hz => cross_cast x p E (mem_erase.mp hz).1 _

theorem cross_var (x : Fin n) (p : Route m) (E : Finset (ZMod m)) (z : Fin n)
    (hm : sigma m ≤ 4) :
    variance (fun q => (cross x p E z q:ℚ)) ≤ 32 * (E.card:ℚ) := by
  by_cases hz : z = x
  · have he : (fun q => (cross x p E z q:ℚ)) = (fun _ : Route m => (0:ℚ)) := by
      funext q
      simp [hz,cross]
    rw [he,variance,ave_const,ave_const]
    exact le_trans (by norm_num : (0-(0:ℚ))^2 ≤ 0) (by positivity)
  let c (j : ZMod m) := if j ∈ E then (1:ℚ) else 0
  have e : (fun q => (cross x p E z q:ℚ)) = cutValue x p c z := by
    funext q
    rw [cross_cast _ _ _ hz, single_eq]
    simp only [rankBit,c,ite_mul,one_mul,zero_mul,← sum_filter,filter_mem_eq_of_subset (subset_univ E)]
  rw [e]
  have hb : ∀ j, TwoBands (cutset x z p j) :=
    fun j => initial_bands _ (cut_valid x z p j)
  refine (unit_variance _ c hb hm).trans_eq ?_
  have ee (j) : c j ^2 = if j ∈ E then (1:ℚ) else 0 := by unfold c; split <;> norm_num
  simp only [ee,sum_boole,filter_mem_eq_of_subset (subset_univ E)]

end LatinGrid
