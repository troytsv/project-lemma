module

public import Lemma039.Independent

@[expose] public section

open Finset
namespace LatinGrid
variable {m : ℕ} [NeZero m]

def arc (x : ZMod m) : ℚ := (x.val : ℚ) * ((m : ℚ) - x.val)

private theorem arc_poly (M D R : ℚ) (n : ℕ) :
    (∑ i ∈ range n, (R + D * i) * (M - (R + D * i))) =
      (n : ℚ) * (R * (M - R) +
        D * (M - 2 * R) * ((n : ℚ) - 1) / 2 -
        D^2 * ((n : ℚ) - 1) * (2 * (n : ℚ) - 1) / 6) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ, ih, Nat.cast_succ]
    ring

private theorem arc_slice {d r : ℕ} (hd : d ∣ m) (hr : r < d) :
    (∑ x ∈ slice (univ : Finset (ZMod m)) d r, arc x) =
      ∑ i ∈ range (m / d),
        ((r : ℚ) + (d : ℚ) * i) *
          ((m : ℚ) - ((r : ℚ) + (d : ℚ) * i)) := by
  have hp : 0 < d := Nat.zero_lt_of_lt hr
  have hlt (i : ℕ) (hi : i ∈ range (m / d)) : r + d * i < m := by
    have hi' : Nat.succ i ≤ m / d := mem_range.mp hi
    have h := Nat.mul_le_mul_left d hi'
    rw [Nat.mul_succ, Nat.mul_div_cancel' hd] at h
    rw [Nat.add_comm r]
    exact (Nat.add_lt_add_left hr _).trans_le h
  unfold slice
  apply sum_nbij' (fun x : ZMod m => x.val / d)
    (fun i : ℕ => ((r + d * i : ℕ) : ZMod m))
  · intro x _
    apply mem_range.mpr
    apply (Nat.div_lt_iff_lt_mul hp).mpr
    rw [Nat.div_mul_cancel hd]
    exact x.val_lt
  · intro i hi
    refine mem_filter.mpr ⟨mem_univ _, ?_⟩
    rw [ZMod.val_natCast_of_lt (hlt i hi), Nat.add_mul_mod_self_left,
      Nat.mod_eq_of_lt hr]
  · intro x hx
    rw [← (mem_filter.mp hx).2, Nat.mod_add_div, ZMod.natCast_zmod_val]
  · intro i hi
    rw [ZMod.val_natCast_of_lt (hlt i hi), Nat.add_mul_div_left _ _ hp,
      Nat.div_eq_of_lt hr, Nat.zero_add]
  · intro x hx
    have he : (r : ℚ) + (d : ℚ) * ((x.val / d : ℕ) : ℚ) = x.val := by
      rw [← Nat.cast_mul, ← Nat.cast_add, ← (mem_filter.mp hx).2,
        Nat.mod_add_div]
    rw [arc, he]

theorem arc_sum (u v : ZMod m) :
    let d := v.val.gcd m
    let t : ℚ := (u.val % d : ℕ)
    (∑ j : ZMod m, arc (u + j * v)) =
      (m : ℚ) * (((m : ℚ)^2 - (d : ℚ)^2) / 6 + t * (d - t)) := by
  let d := v.val.gcd m
  let r := u.val % d
  have hd : d ∣ m := Nat.gcd_dvd_right _ _
  have hr : r < d := Nat.mod_lt _ (Nat.gcd_pos_of_pos_right _ (NeZero.pos m))
  have lies (j : ZMod m) : (u + j * v).val % d = r := by
    change (u + j * v).val % d = u.val % d
    rw [key_sub hd, add_sub_cancel_left, mul_comm j v, ZMod.val_mul]
    exact (Nat.dvd_mod_iff hd).mpr
      (dvd_mul_of_dvd_left (Nat.gcd_dvd_left _ _) _)
  have count (x : ZMod m) (hx : x ∈ slice univ d r) :
      #{j : ZMod m | u + j * v = x} = d := by
    have hx' : v.val.gcd m ∣ (x - u).val :=
      (key_sub hd x u).mp (mem_filter.mp hx).2
    have hf : ({j : ZMod m | u + j * v = x} : Finset (ZMod m)) =
        ({j : ZMod m | v * j = x - u} : Finset (ZMod m)) := by
      ext j
      rw [mem_filter, mem_filter, eq_sub_iff_add_eq', mul_comm j v]
    rw [hf, slopes, ite_eq_left hx']
  have hcore : (∑ j : ZMod m, arc (u + j * v)) =
      (d : ℚ) * ∑ x ∈ slice (univ : Finset (ZMod m)) d r, arc x := by
    rw [← Finset.sum_fiberwise_of_maps_to' (s := univ)
      (g := fun j : ZMod m => u + j * v) (t := slice univ d r)
      (fun j _ => mem_filter.mpr ⟨mem_univ _, lies j⟩) arc, mul_sum]
    apply sum_congr rfl
    intro x hx
    rw [sum_const, nsmul_eq_mul, count x hx]
  change _ = (m : ℚ) * (((m : ℚ)^2 - (d : ℚ)^2) / 6 +
    (r : ℚ) * ((d : ℚ) - r))
  rw [hcore, arc_slice hd hr, arc_poly]
  have hm : (m : ℚ) = (d : ℚ) * ((m / d : ℕ) : ℚ) := by
    exact_mod_cast (Nat.mul_div_cancel' hd).symm
  rw [hm]
  ring

end LatinGrid
