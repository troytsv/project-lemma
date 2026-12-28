module

public import Lemma039.LatinBTCore

@[expose] public section

open Finset LatinPhase
noncomputable section
namespace LatinBetween

variable {m : ℕ} [NeZero m]

omit [NeZero m] in
theorem ord_mul (w : ZMod m) : w.val.gcd m * ord w = m :=
  Nat.mul_div_cancel' (Nat.gcd_dvd_right _ _)

omit [NeZero m] in
theorem ord_dvd (w : ZMod m) : ord w ∣ m :=
  ⟨w.val.gcd m, by rw [mul_comm, ord_mul]⟩

theorem ord_pos (w : ZMod m) : 0 < ord w :=
  Nat.pos_of_dvd_of_pos (ord_dvd w) (NeZero.pos m)

theorem ord_additive (w : ZMod m) : ord w = addOrderOf w := by
  simpa only [ord, ZMod.natCast_zmod_val, Nat.gcd_comm m] using
    (ZMod.addOrderOf_coe w.val (NeZero.ne m)).symm

omit [NeZero m] in
theorem det_moves (b c : H m) :
    ∃ u v : H m, dot b u = ((det b c).val.gcd m : ZMod m) ∧ dot c u = 0 ∧
      dot b v = 0 ∧ dot c v = ((det b c).val.gcd m : ZMod m) := by
  let t := (det b c)⁻¹
  refine ⟨(c.2*t,-c.1*t),(-b.2*t,b.1*t),?_,?_,?_,?_⟩
  · rw [← ZMod.mul_inv_eq_gcd]
    change c.2*t*b.1 + -c.1*t*b.2 = (b.1*c.2-b.2*c.1)*t
    ring
  · change c.2*t*c.1 + -c.1*t*c.2 = 0
    ring
  · change -b.2*t*b.1 + b.1*t*b.2 = 0
    ring
  · rw [← ZMod.mul_inv_eq_gcd]
    change -b.2*t*c.1 + b.1*t*c.2 = (b.1*c.2-b.2*c.1)*t
    ring

/-- A primitive row makes the alternating linear functional onto. -/
theorem det_one {b : H m} (hb : b ∈ L m) : ∃ u : H m, det b u = 1 := by
  obtain ⟨v,hv⟩ := bezout_vec m b.1.val b.2.val
  change dot v (res m (rep b)) = (content m (rep b) : ZMod m) at hv
  rw [res_rep,mem_L.mp hb,Nat.cast_one] at hv
  refine ⟨(-v.2,v.1),?_⟩
  rw [← hv]
  simp only [dot,det]
  ring

/-- Counting preimages by translations. -/
theorem det_sum {b : H m} (hb : b ∈ L m) (f : ZMod m → ℝ) :
    (∑ c : H m, f (det b c)) = (m:ℝ) * ∑ w : ZMod m, f w := by
  obtain ⟨u,hu⟩ := det_one hb
  have hm : (m:ℝ) ≠ 0 := by exact_mod_cast NeZero.ne m
  have shift_sum (w : ZMod m) :
      (∑ c : H m, f (det b c + w)) = ∑ c : H m, f (det b c) := by
    let v : H m := (w*u.1,w*u.2)
    refine Eq.trans ?_ (Equiv.sum_comp (Equiv.addRight v) (fun c => f (det b c)))
    refine sum_congr rfl fun c _ => congrArg f ?_
    change det b c + w = det b (c+v)
    calc
      _ = det b c + w*det b u := by rw [hu,mul_one]
      _ = _ := by simp only [v,det,Prod.fst_add,Prod.snd_add]; ring
  apply mul_left_cancel₀ hm
  calc
    _ = ∑ _ : ZMod m, ∑ c : H m, f (det b c) := by
      rw [sum_const, card_univ, ZMod.card, nsmul_eq_mul]
    _ = ∑ w : ZMod m, ∑ c : H m, f (det b c+w) :=
      sum_congr rfl fun w _ => (shift_sum w).symm
    _ = ∑ _ : H m, ∑ w : ZMod m, f w := by
      rw [sum_comm]
      exact sum_congr rfl fun c _ => Equiv.sum_comp (Equiv.addLeft (det b c)) f
    _ = _ := by rw [sum_const,card_univ,card_H,nsmul_eq_mul,Nat.cast_pow,sq,mul_assoc]

end LatinBetween
end
