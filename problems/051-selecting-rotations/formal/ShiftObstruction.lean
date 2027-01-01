import ShiftTriple

/-! The two restrictions in the triple construction are necessary for these
particular checks. No obstruction for arbitrary spaces is being asserted. -/
namespace TriplePeriod.RotationCount.Stride.Parity

open Finset
variable {n r d : ℕ}

private theorem odd_rows (len : n = 6*r) (odd : r%2 = 1) (hd : d%6 = 2) :
    ¬ Covers (LinearMap.ker (tripleMap n r d)) := by
  let x : Word n := fun i => if i.val%6 = 3 then 1 else 0
  have letter (i : ℕ) : x (i : ZMod n) = if i%6 = 3 then 1 else 0 := by
    dsimp only [x]
    rw [ZMod.val_natCast, Nat.mod_mod_of_dvd _ (show 6 ∣ n from ⟨r,len⟩)]
  have bit (s : ℕ) : chord n d s x = bitAt s := by
    rw [value, letter, letter, bitAt]
    by_cases h : s%6 = 1
    · rw [ite_eq_right (show s%6 ≠ 3 by omega), ite_eq_left (show (s+d)%6 = 3 by omega),
        ite_eq_left (show s%6 = 1 ∨ s%6 = 3 from Or.inl h), zero_add]
    · rw [ite_eq_right (show (s+d)%6 ≠ 3 by omega), add_zero]
      simp only [h, false_or]
  have repeated (s : ℕ) : E n r d s x = bitAt s := by
    change (∑ i ∈ range r, chord n d (s+6*i) x) = _
    have each (i : ℕ) (_ : i ∈ range r) : chord n d (s+6*i) x = bitAt s := by
      rw [bit]
      unfold bitAt
      rw [Nat.add_mul_mod_self_left]
    let k := r - 1
    have size : r = k + 1 := by dsimp only [k]; omega
    have even : k%2 = 0 := by dsimp only [k]; omega
    rw [sum_congr rfl each, size, sum_range_succ, evenSum even, zero_add]
  intro cov
  obtain ⟨s, hit⟩ := cov x
  rw [LinearMap.mem_ker, read_three, repeated, repeated, repeated, bit, bit] at hit
  have res := (firstTwo s).mp
    ⟨congrArg Prod.fst hit, congrArg (fun p : Bit × Bit × Bit => p.2.1) hit⟩
  have last : bitAt s + bitAt (s+3) = 0 :=
    congrArg (fun p : Bit × Bit × Bit => p.2.2) hit
  unfold bitAt at last
  rw [ite_eq_right (show ¬(s%6 = 1 ∨ s%6 = 3) by omega),
    ite_eq_left (show (s+3)%6 = 1 ∨ (s+3)%6 = 3 by omega), zero_add] at last
  exact one_ne_zero last

private theorem even_cycle (len : n = 6*r) (hd : d%6 = 2)
    (even : ¬∃ w : ℕ, n ∣ (2*w+1)*d) :
    ∃ x : Word n, ∀ s : ℕ, chord n d s x = if s%2 = 1 then 1 else 0 := by
  let g := Nat.gcd n d
  let u := n/g
  let v := d/g
  have gp : 0 < g := Nat.gcd_pos_of_pos_right n (by omega : 0 < d)
  have ng : g*u = n := Nat.mul_div_cancel' (Nat.gcd_dvd_left n d)
  have dg : g*v = d := Nat.mul_div_cancel' (Nat.gcd_dvd_right n d)
  have hu : 2 ∣ u := by
    by_contra hu
    apply even
    refine ⟨u/2, v, ?_⟩
    calc
      (2*(u/2)+1)*d = u*d := by rw [show 2*(u/2)+1 = u by omega]
      _ = u*(g*v) := congrArg (u * ·) dg.symm
      _ = g*(u*v) := Nat.mul_left_comm _ _ _
      _ = n*v := by rw [← Nat.mul_assoc, ng]
  have hv : v%2 = 1 := by
    have cop : Nat.Coprime u v := Nat.coprime_div_gcd_div_gcd gp
    have ne : ¬ 2 ∣ v := fun h => Nat.not_coprime_of_dvd_of_dvd (by decide : 1 < 2) hu h cop
    omega
  have pairs : g*2 ∣ n := by
    rw [← ng]
    exact Nat.mul_dvd_mul_left g hu
  let f (i : ℕ) : Bit := if i%2 = 1 ∧ (i/g)%2 = 1 then 1 else 0
  let x : Word n := fun j => f j.val
  have val (i : ℕ) : x (i : ZMod n) = f i := by
    dsimp only [x, f]
    rw [ZMod.val_natCast, Nat.mod_mod_of_dvd i (show 2 ∣ n by omega),
      ← Nat.mod_mul_right_div_self (i%n) g 2, Nat.mod_mod_of_dvd i pairs,
      Nat.mod_mul_right_div_self]
  refine ⟨x, ?_⟩
  intro s
  have step : (s+d)/g = s/g + v := by
    rw [← dg, Nat.add_mul_div_left _ _ gp]
  rw [value, val, val]
  dsimp only [f]
  rw [step]
  by_cases odd : s%2 = 1
  · rw [ite_eq_left odd]
    by_cases turn : (s/g)%2 = 1
    · rw [ite_eq_left (And.intro odd turn),
        ite_eq_right (show ¬((s+d)%2 = 1 ∧ (s/g+v)%2 = 1) by omega), add_zero]
    · rw [ite_eq_right (show ¬(s%2 = 1 ∧ (s/g)%2 = 1) by omega),
        ite_eq_left (show (s+d)%2 = 1 ∧ (s/g+v)%2 = 1 by omega), zero_add]
  · rw [ite_eq_right odd, ite_eq_right (show ¬(s%2 = 1 ∧ (s/g)%2 = 1) by omega),
      ite_eq_right (show ¬((s+d)%2 = 1 ∧ (s/g+v)%2 = 1) by omega), zero_add]

theorem triple_iff (len : n = 6*r) (hd : d%6 = 2) :
    Covers (LinearMap.ker (tripleMap n r d)) ↔
    r%2 = 0 ∧ ∃ w : ℕ, n ∣ (2*w+1)*d := by
  constructor
  · intro cov
    constructor
    · by_contra ne
      exact odd_rows len (by omega) hd cov
    · by_contra bad
      obtain ⟨x, hx⟩ := even_cycle len hd bad
      obtain ⟨s, hs⟩ := cov x
      rw [LinearMap.mem_ker, read_three] at hs
      have last : chord n d s x + chord n d (s+3) x = 0 :=
        congrArg (fun p : Bit × Bit × Bit => p.2.2) hs
      rw [hx, hx] at last
      by_cases odd : s%2 = 1
      · rw [ite_eq_left odd, ite_eq_right (show (s+3)%2 ≠ 1 by omega), add_zero] at last
        exact one_ne_zero last
      · rw [ite_eq_right odd, ite_eq_left (show (s+3)%2 = 1 by omega), zero_add] at last
        exact one_ne_zero last
  · rintro ⟨hr, ho⟩
    exact covers len hr hd ho

end TriplePeriod.RotationCount.Stride.Parity
