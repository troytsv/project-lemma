module

public import Lemma036.Classes

@[expose] public section

open Finset
namespace LatinGrid
variable {m : ℕ} [NeZero m]

/-- Uniform sample (initial value, slope). -/
def atRow (j : ZMod m) (p : ZMod m × ZMod m) := p.1 + j * p.2

/-- Taking the difference in the cyclic group avoids truncated subtraction. -/
def lag (j l : ZMod m) := (j - l).val.gcd m

omit [NeZero m] in
theorem lag_dvd (j l : ZMod m) : lag j l ∣ m := Nat.gcd_dvd_right _ _
theorem lag_pos (j l : ZMod m) : 0 < lag j l :=
  Nat.gcd_pos_of_pos_right _ (NeZero.pos _)

theorem lag_comm (j l : ZMod m) : lag j l = lag l j := by
  have aux (a : ZMod m) : a.val.gcd m = m / addOrderOf a := by
    have h : addOrderOf a = m / a.val.gcd m := by
      simpa only [ZMod.natCast_zmod_val, Nat.gcd_comm m] using
        ZMod.addOrderOf_coe a.val (NeZero.ne m)
    rw [h, Nat.div_div_self (Nat.gcd_dvd_right _ _) (NeZero.ne m)]
  unfold lag
  rw [aux, aux, ← neg_sub l j, addOrderOf_neg]

theorem key_sub {d : ℕ} (hd : d ∣ m) (x y : ZMod m) :
    x.val % d = y.val % d ↔ d ∣ (x - y).val := by
  change x.val ≡ y.val [MOD d] ↔ _
  rw [← ZMod.natCast_eq_natCast_iff, ← sub_eq_zero, ← CharP.cast_eq_zero_iff (ZMod d) d]
  let π := ZMod.castHom hd (ZMod d)
  have h (a : ZMod m) : π a = ↑a.val := ZMod.cast_eq_val a
  rw [← h, ← h, ← h, map_sub]

theorem annihilator (a v : ZMod m) :
    a * v = 0 ↔ m / a.val.gcd m ∣ v.val := by
  have ha : addOrderOf a = m / a.val.gcd m := by
    simpa only [ZMod.natCast_zmod_val, Nat.gcd_comm m] using
      ZMod.addOrderOf_coe a.val (NeZero.ne m)
  rw [← ha, addOrderOf_dvd_iff_nsmul_eq_zero, nsmul_eq_mul,
    ZMod.natCast_zmod_val, mul_comm]

theorem slopes (a b : ZMod m) :
    #{v : ZMod m | a*v = b} = if a.val.gcd m ∣ b.val then a.val.gcd m else 0 := by
  let d := a.val.gcd m
  have hd : d ∣ m := Nat.gcd_dvd_right _ _
  have hp : 0 < m/d := Nat.div_pos (Nat.le_of_dvd (NeZero.pos _) hd)
    (Nat.gcd_pos_of_pos_right _ (NeZero.pos _))
  split_ifs with h
  · obtain ⟨t, ht⟩ := h
    let v₀ := a⁻¹ * t
    have hv : a * v₀ = b := by
      unfold v₀
      rw [← mul_assoc, ZMod.mul_inv_eq_gcd, ← Nat.cast_mul, ← ht, ZMod.natCast_zmod_val]
    have hc := card_slice (Nat.div_dvd_of_dvd hd) hp
    rw [Nat.div_div_self hd (NeZero.ne _)] at hc
    refine Eq.trans ?_ hc
    have he (v : ZMod m) : a * v = b ↔ (v - v₀).val % (m/d) = 0 := by
      rw [← hv, ← sub_eq_zero, ← mul_sub, annihilator, Nat.dvd_iff_mod_eq_zero]
    apply card_nbij' (· - v₀) (· + v₀)
    · intro v hv'
      exact mem_filter.mpr ⟨mem_univ _, (he _).mp (mem_filter.mp hv').2⟩
    · intro v hv'
      exact mem_filter.mpr ⟨mem_univ _, (he _).mpr (by
        rw [add_sub_cancel_right]
        exact (mem_filter.mp hv').2)⟩
    · exact fun v _ => sub_add_cancel v v₀
    · exact fun v _ => add_sub_cancel_right v v₀
  · apply card_eq_zero.mpr
    apply eq_empty_of_forall_notMem
    intro v hv
    replace hv := (mem_filter.mp hv).2
    apply h
    rw [← hv, ZMod.val_mul]
    exact (Nat.dvd_mod_iff hd).mpr (dvd_mul_of_dvd_left (Nat.gcd_dvd_left _ _) _)

theorem pair_law (j l x y : ZMod m) :
    #{p : ZMod m × ZMod m | atRow j p = x ∧ atRow l p = y} =
      if x.val % lag j l = y.val % lag j l then lag j l else 0 := by
  rw [if_congr (key_sub (lag_dvd j l) x y) rfl rfl]
  refine Eq.trans ?_ (slopes (j-l) (x-y))
  apply card_nbij' Prod.snd (fun v => (x - j*v, v))
  · intro p hp
    obtain ⟨hx,hy⟩ := (mem_filter.mp hp).2
    exact mem_filter.mpr ⟨mem_univ _, by rw [← hx, ← hy]; unfold atRow; ring⟩
  · intro v hv
    have h := (mem_filter.mp hv).2
    refine mem_filter.mpr ⟨mem_univ _, sub_add_cancel _ _, ?_⟩
    change x - j*v + l*v = y
    rw [show x-j*v+l*v = x-(j-l)*v by ring,h]
    exact sub_sub_cancel _ _
  · intro p hp
    exact Prod.ext (sub_eq_iff_eq_add.mpr (mem_filter.mp hp).2.1.symm) rfl
  · exact fun _ _ => rfl

end LatinGrid

