import ShiftParity

/-! One short word proves indispensability and supplies all three pivots. -/
namespace TriplePeriod.RotationCount.Stride.Parity

open Finset Module
noncomputable section

variable {n r d : ℕ}

def pulse (n : ℕ) : Word n :=
  fun j => if j.val % 6 = 3 ∧ j.val ≠ 3 then 1 else 0

private theorem oneGap (hr : r % 2 = 0) (hp : 2 ≤ r) :
    (∑ i ∈ range r, if i ≠ 0 then (1 : Bit) else 0) = 1 := by
  let k := r - 2
  have dec : r = k + 1 + 1 := by dsimp only [k]; omega
  have even : k % 2 = 0 := by dsimp only [k]; omega
  rw [dec, sum_range_succ']
  have entry (i : ℕ) (_ : i ∈ range (k+1)) : (if i+1 ≠ 0 then (1 : Bit) else 0) = 1 :=
    ite_eq_left (Nat.succ_ne_zero i)
  rw [sum_congr rfl entry, sum_range_succ, evenSum even, zero_add,
    ite_eq_right (by decide : ¬ ((0 : ℕ) ≠ 0)), add_zero]

private theorem totalPulse (len : n = 6*r) (hr : r % 2 = 0) (hp : 2 ≤ r) (s : ℕ) :
    sum6 r (fun t => pulse n (t : ZMod n)) s = if s % 6 = 3 then 1 else 0 := by
  have eq := repeat6 _ (six len (pulse n)) (s%6) (s/6)
  rw [Nat.mod_add_div] at eq
  rw [eq]
  have entry (i : ℕ) (hi : i ∈ range r) :
      pulse n ((s%6+6*i : ℕ) : ZMod n) = if s%6 = 3 ∧ i ≠ 0 then 1 else 0 := by
    have lt := mem_range.mp hi
    unfold pulse
    rw [ZMod.val_natCast_of_lt (show s%6+6*i < n by omega)]
    have cond : ((s%6+6*i)%6 = 3 ∧ s%6+6*i ≠ 3) ↔ s%6 = 3 ∧ i ≠ 0 := by omega
    simp only [cond]
  rw [sum6, sum_congr rfl entry]
  by_cases he : s%6 = 3
  · simp only [he, eq_self, true_and, ite_true]
    exact oneGap hr hp
  · simp [he]

def bitAt (s : ℕ) : Bit := if s%6 = 1 ∨ s%6 = 3 then 1 else 0

private theorem pulseE (len : n = 6*r) (hr : r % 2 = 0) (hp : 2 ≤ r) (hd : d % 6 = 2)
    (s : ℕ) : E n r d s (pulse n) = bitAt s := by
  rw [columns len hd, totalPulse len hr hp, totalPulse len hr hp]
  unfold bitAt
  by_cases a : s%6 = 1
  · rw [ite_eq_right (show s%6 ≠ 3 by omega), ite_eq_left (show (s+2)%6 = 3 by omega),
      ite_eq_left (show s%6 = 1 ∨ s%6 = 3 from Or.inl a), zero_add]
  · rw [ite_eq_right (show (s+2)%6 ≠ 3 by omega), add_zero]
    simp only [a, false_or]

theorem firstTwo (s : ℕ) :
    bitAt (s+2) + bitAt (s+5) = 0 ∧ bitAt (s+4) = 0 ↔ s%6 = 0 := by
  have row (i : ℕ) : bitAt (s+i) = bitAt (s%6+i) := by
    unfold bitAt
    rw [Nat.mod_add_mod]
  rw [row 2, row 5, row 4]
  exact (show ∀ i : Fin 6, bitAt (i.val+2) + bitAt (i.val+5) = 0 ∧
    bitAt (i.val+4) = 0 ↔ i.val = 0 by decide) ⟨s%6, by omega⟩

private theorem lastBit (len : n = 6*r) (hd : d%6 = 2)
    (s : ℕ) (hs : s < n) (res : s%6 = 0) :
    chord n d s (pulse n) + chord n d (s+3) (pulse n) = if s = 0 then 0 else 1 := by
  have off (j : ℕ) (hj : j%6 ≠ 3) : pulse n (j : ZMod n) = 0 := by
    unfold pulse
    rw [ZMod.val_natCast, Nat.mod_mod_of_dvd j (show 6 ∣ n from ⟨r,len⟩),
      ite_eq_right (show ¬(j%6 = 3 ∧ j%n ≠ 3) from fun h => hj h.1)]
  rw [value, value, off s (by omega), off (s+d) (by omega), off (s+3+d) (by omega),
    zero_add, zero_add, add_zero]
  unfold pulse
  rw [ZMod.val_natCast_of_lt (show s+3 < n by omega)]
  by_cases z : s = 0
  · rw [ite_eq_right (show ¬((s+3)%6 = 3 ∧ s+3 ≠ 3) by omega), ite_eq_left z]
  · rw [ite_eq_left (show (s+3)%6 = 3 ∧ s+3 ≠ 3 by omega), ite_eq_right z]

private theorem runPulse (len : n = 6*r) (hr : r%2 = 0) (hp : 2 ≤ r) (hd : d%6 = 2)
    (s : ℕ) : tripleMap n r d (move s (pulse n)) =
      (bitAt (s+2) + bitAt (s+5), bitAt (s+4),
        chord n d s (pulse n) + chord n d (s+3) (pulse n)) := by
  rw [read_three, pulseE len hr hp hd, pulseE len hr hp hd, pulseE len hr hp hd]

theorem triple_essential (len : n = 6*r) (hr : r%2 = 0) (hp : 2 ≤ r) (hd : d%6 = 2)
    (oddOrder : ∃ w : ℕ, n ∣ (2*w+1)*d) :
    Essential (LinearMap.ker (tripleMap n r d)) := by
  refine ⟨covers len hr hd oddOrder, pulse n, ⟨0, by omega⟩, ?_⟩
  intro i
  rw [LinearMap.mem_ker, runPulse len hr hp hd]
  constructor
  · intro good
    have res := (firstTwo i.val).mp
      ⟨congrArg Prod.fst good, congrArg (fun p : Bit × Bit × Bit => p.2.1) good⟩
    have last := lastBit len hd i.val i.isLt res
    have hit : chord n d i.val (pulse n) + chord n d (i.val+3) (pulse n) = 0 :=
      congrArg (fun p : Bit × Bit × Bit => p.2.2) good
    by_cases z : i.val = 0
    · exact Fin.ext z
    · rw [last, ite_eq_right z] at hit
      exact False.elim (one_ne_zero hit)
  · intro hi
    have z : i.val = 0 := congrArg (fun z : Fin n => z.val) hi
    have res : i.val%6 = 0 := by omega
    obtain ⟨a,b⟩ := (firstTwo i.val).mpr res
    change (_, _, _) = ((0 : Bit), (0 : Bit), (0 : Bit))
    rw [a, b, lastBit len hd i.val i.isLt res, ite_eq_left z]

theorem triple_rank [NeZero n] (len : n = 6*r) (hr : r%2 = 0) (hp : 2 ≤ r)
    (hd : d%6 = 2) : finrank Bit (LinearMap.ker (tripleMap n r d)) + 3 = n := by
  let : Field Bit := Field.ofIsUnitOrEqZero (fun b => by
    rcases bit_cases b with rfl | rfl
    · exact Or.inr rfl
    · exact Or.inl isUnit_one)
  let w (i : ℕ) := move i (pulse n)
  let z (i : ℕ) := chord n d i (pulse n) + chord n d (i+3) (pulse n)
  have f1 : tripleMap n r d (w 1) = (1, 0, z 1) := by
    exact (runPulse len hr hp hd 1).trans rfl
  have f3 : tripleMap n r d (w 3) = (0, 1, z 3) := by
    exact (runPulse len hr hp hd 3).trans rfl
  have f6 : tripleMap n r d (w 6) = (0, 0, 1) := by
    refine (runPulse len hr hp hd 6).trans ?_
    exact congrArg (fun t : Bit => ((0 : Bit), (0 : Bit), t))
      ((lastBit len hd 6 (by omega) (by decide)).trans (by decide))
  have sur : Function.Surjective (tripleMap n r d) := by
    rintro ⟨a,b,c⟩
    let t := c - (a*z 1 + b*z 3)
    refine ⟨a • w 1 + b • w 3 + t • w 6, ?_⟩
    rw [map_add, map_add, map_smul, map_smul, map_smul, f1, f3, f6]
    change (a*1+b*0+t*0, a*0+b*1+t*0, a*z 1+b*z 3+t*1) = (a,b,c)
    simp only [mul_one, mul_zero, add_zero, zero_add]
    dsimp only [t]
    rw [add_comm (a*z 1+b*z 3), sub_add_cancel]
  have rank := (tripleMap n r d).finrank_range_add_finrank_ker
  have big : finrank Bit (Word n) = n := (finrank_pi Bit).trans (ZMod.card n)
  rw [LinearMap.range_eq_top.mpr sur, finrank_top, finrank_prod, finrank_prod,
    CommSemiring.finrank_self, big] at rank
  omega

end
end TriplePeriod.RotationCount.Stride.Parity
