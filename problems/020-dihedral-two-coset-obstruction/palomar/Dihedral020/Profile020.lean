module

public import Mathlib.Tactic
public import Mathlib.Data.ZMod.Basic

@[expose] public section

open scoped BigOperators

namespace Two020

private theorem term_eq_of_sum_eq {ι : Type*} [Fintype ι] {f g : ι → ℕ}
    (hle : ∀ j, f j ≤ g j) (hsum : (∑ j, f j) = ∑ j, g j) (j : ι) :
    f j = g j := by
  by_contra h
  have hstrict := Finset.sum_lt_sum (s := Finset.univ)
    (fun i _ => hle i) ⟨j, Finset.mem_univ j, lt_of_le_of_ne (hle j) h⟩
  omega

private theorem two_terms_le_sum {ι : Type*} [Fintype ι] (f : ι → ℕ)
    {i j : ι} (hij : i ≠ j) : f i + f j ≤ ∑ x, f x := by
  classical
  calc
    f i + f j = ∑ x ∈ ({i, j} : Finset ι), f x := by simp [hij]
    _ ≤ ∑ x, f x := Finset.sum_le_sum_of_subset (Finset.subset_univ _)

private theorem profile_positive {p : ℕ} [Fact p.Prime] (b : ZMod p → ℕ)
    (hpos : ∀ j, 0 < b j) (hsize : (∑ j, b j) = p + 1) :
    ∃ t, b t = 2 ∧ ∀ j, j ≠ t → b j = 1 := by
  have hconst : (∑ _j : ZMod p, (1 : ℕ)) = p := by simp [ZMod.card]
  have hex : ∃ t, 2 ≤ b t := by
    by_contra! hn
    have heq : b = fun _ => 1 := funext (fun j => by have := hpos j; have := hn j; omega)
    rw [heq] at hsize
    exact Nat.succ_ne_self p (hsize.symm.trans hconst)
  obtain ⟨t, ht⟩ := hex
  let supply (j : ZMod p) := b j - 1
  have hsum : (∑ j, supply j) + p = ∑ j, b j := by
    calc
      _ = (∑ j, supply j) + ∑ _j : ZMod p, (1 : ℕ) := congrArg (_ + ·) hconst.symm
      _ = _ := by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl (fun j _ => by dsimp [supply]; have := hpos j; omega)
  have htupper : supply t ≤ ∑ j, supply j :=
    Finset.single_le_sum (f := supply) (fun _ _ => Nat.zero_le _) (Finset.mem_univ t)
  refine ⟨t, by dsimp [supply] at htupper hsum; omega, ?_⟩
  intro j hj
  have hpair := two_terms_le_sum supply hj
  dsimp [supply] at hpair hsum
  have := hpos j
  omega

theorem profile {p u v : ℕ} [Fact p.Prime] (hp : 7 ≤ p) (_hu : 0 < u)
    (hv : 0 < v) (huv : v ≤ u) (hub : u ≤ p) (b : ZMod p → ℕ)
    (size : u + v + (∑ j, b j) = 2 * p + 1)
    (hprod : p * p ≤ (u + v) * (∑ j, b j))
    (rows : ∀ j, p ≤ u * b j + v * b (j - 1)) :
    (∀ j, b j = 1) ∨
      (u + v = p ∧ ∃ t, b t = 2 ∧ ∀ j, j ≠ t → b j = 1) := by
  classical
  have hprime : p.Prime := Fact.out
  have hodd := hprime.eq_two_or_odd.resolve_left (by omega)
  have hconst (c : ℕ) : (∑ _j : ZMod p, c) = p * c := by simp [ZMod.card]
  have shiftSub (f : ZMod p → ℕ) : (∑ j, f (j - 1)) = ∑ j, f j :=
    (Equiv.subRight (1 : ZMod p)).sum_comp f
  have shiftAdd (f : ZMod p → ℕ) : (∑ j, f (j + 1)) = ∑ j, f j :=
    Equiv.sum_comp (Equiv.addRight (1 : ZMod p)) f
  have hone : (∑ _j : ZMod p, (1 : ℕ)) = p := by simp [ZMod.card]
  have htwo : (2 : ZMod p) ≠ 0 := by
    intro h
    have hval := ZMod.val_natCast_of_lt (n := p) (a := 2) (by omega)
    norm_num at hval
    rw [h, ZMod.val_zero] at hval
    omega
  by_cases hsmall : u + v < p
  · -- Count deficits and surpluses against the average multiplicity 3/2.
    let need (j : ZMod p) := 3 - 2 * b j
    let supply (j : ZMod p) := 2 * b j - 3
    have point (j : ZMod p) : need j ≤ supply (j - 1) := by
      have hj := rows j
      dsimp [need, supply]
      by_cases hz : b j = 0
      · have he : 3 ≤ b (j - 1) := by
          by_contra! ht
          have hm := Nat.mul_le_mul_left v (show b (j - 1) ≤ 2 by omega)
          rw [hz, Nat.mul_zero, Nat.zero_add] at hj
          omega
        omega
      · by_cases ho : b j = 1
        · have he : 2 ≤ b (j - 1) := by
            by_contra! ht
            have hm := Nat.mul_le_mul_left v (show b (j - 1) ≤ 1 by omega)
            rw [ho, Nat.mul_one] at hj
            omega
          omega
        · omega
    have hsum := Finset.sum_le_sum (s := Finset.univ) (fun j _ => point j)
    rw [shiftSub] at hsum
    have hbalance : (∑ j, need j) + 2 * (∑ j, b j) = (∑ j, supply j) + p * 3 := by
      rw [Finset.mul_sum, ← hconst 3, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl (fun j _ => by dsimp [need, supply]; omega)
    let r := p - (u + v)
    have hr : u + v + r = p := by dsimp [r]; omega
    have hb : (∑ j, b j) = p + 1 + r := by omega
    have hspread : 2 * r + 2 ≥ p := by omega
    have hrp : r * (r + 1) ≤ p := by
      rw [hb] at hprod
      nlinarith
    have hr3 : r ≤ 2 := by
      by_contra! hh
      have hm := Nat.mul_le_mul_right (r + 1) (show 3 ≤ r by omega)
      nlinarith
    omega
  · -- Each empty residue borrows positive surplus from its predecessor.
    let zero (j : ZMod p) := if b j = 0 then 1 else 0
    let supply (j : ZMod p) := b j - 1
    have hbalance : (∑ j, supply j) + p = (∑ j, b j) + ∑ j, zero j := by
      calc
        _ = (∑ j, supply j) + ∑ _j : ZMod p, (1 : ℕ) := congrArg (_ + ·) hone.symm
        _ = _ := by
          rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl (fun j _ => by dsimp [zero, supply]; split <;> omega)
    have hvlt : v < p := by
      by_contra! h
      have he : u + v = 2 * p := by omega
      have hb : (∑ j, b j) = 1 := by omega
      rw [he, hb, Nat.mul_one] at hprod
      have hm := Nat.mul_le_mul_left p (show 3 ≤ p by omega)
      nlinarith
    have prevTwo (j : ZMod p) (hz : b j = 0) : 2 ≤ b (j - 1) := by
      have hj := rows j
      rw [hz, Nat.mul_zero, Nat.zero_add] at hj
      by_contra! ht
      have hm := Nat.mul_le_mul_left v (show b (j - 1) ≤ 1 by omega)
      omega
    have prevThree (hv2 : 2 * v < p) (j : ZMod p) (hz : b j = 0) :
        3 ≤ b (j - 1) := by
      have hj := rows j
      rw [hz, Nat.mul_zero, Nat.zero_add] at hj
      by_contra! ht
      have hm := Nat.mul_le_mul_left v (show b (j - 1) ≤ 2 by omega)
      omega
    have nextTwo (hu' : u < p) (j : ZMod p) (hz : b j = 0) : 2 ≤ b (j + 1) := by
      have hj := rows (j + 1)
      rw [add_sub_cancel_right, hz, Nat.mul_zero, Nat.add_zero] at hj
      by_contra! ht
      have hm := Nat.mul_le_mul_left u (show b (j + 1) ≤ 1 by omega)
      omega
    have onePrev (j : ZMod p) : zero j ≤ supply (j - 1) := by
      by_cases hz : b j = 0
      · have := prevTwo j hz
        simp [zero, supply, hz]
        omega
      · simp [zero, hz]
    have twoPrev (hv2 : 2 * v < p) (j : ZMod p) : 2 * zero j ≤ supply (j - 1) := by
      by_cases hz : b j = 0
      · have := prevThree hv2 j hz
        simp [zero, supply, hz]
        omega
      · simp [zero, hz]
    have hcount : (∑ j, zero j) ≤ ∑ j, supply j := by
      simpa only [shiftSub] using
        (Finset.sum_le_sum (s := Finset.univ) (fun j _ => onePrev j))
    have hcount2 (hv2 : 2 * v < p) : 2 * (∑ j, zero j) ≤ ∑ j, supply j := by
      rw [Finset.mul_sum, ← shiftSub supply]
      exact Finset.sum_le_sum (fun j _ => twoPrev hv2 j)
    have hposOfZeroSum (hzero : (∑ j, zero j) = 0) (j : ZMod p) : 0 < b j := by
      have hterm : zero j ≤ ∑ j, zero j :=
        Finset.single_le_sum (f := zero) (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
      by_contra! hn
      have hz : b j = 0 := by omega
      simp [zero, hz, hzero] at hterm
    by_cases hbalanced : u + v = p
    · right
      refine ⟨hbalanced, profile_positive b ?_ (by omega)⟩
      have hv2 : 2 * v < p := by omega
      have hcnt := hcount2 hv2
      intro j
      by_contra! hn
      have hz : b j = 0 := by omega
      have hbefore := prevThree hv2 j hz
      have hafter := nextTwo (by omega) j hz
      have hdiff : j - 1 ≠ j + 1 := by
        intro he
        apply htwo
        linear_combination -he
      have hpair := two_terms_le_sum supply hdiff
      dsimp [supply] at hpair hbalance hcnt
      omega
    · left
      have hb : (∑ j, b j) = p := by omega
      have ha : u + v = p + 1 := by omega
      have hpos : ∀ j, 0 < b j := by
        by_cases hv2 : 2 * v < p
        · exact hposOfZeroSum (by have := hcount2 hv2; omega)
        · have hu' : u < p := by omega
          have hsame : (∑ j, zero j) = ∑ j, supply j := by omega
          have eqPrev (j : ZMod p) : zero j = supply (j - 1) :=
            term_eq_of_sum_eq onePrev (by rw [shiftSub, hsame]) j
          have eqNext (j : ZMod p) : zero j = supply (j + 1) := by
            refine term_eq_of_sum_eq (f := zero) (g := fun i => supply (i + 1)) (fun i => ?_) (by rw [shiftAdd, hsame]) j
            by_cases hz : b i = 0
            · have := nextTwo hu' i hz
              simp [zero, supply, hz]
              omega
            · simp [zero, hz]
          -- Tightness in both directions makes the empty residues invariant under +2.
          have periodic (j : ZMod p) : zero (j + 2) = zero j := by
            rw [eqPrev (j + 2), eqNext j]
            congr 1
            ring
          intro j
          by_contra! hn
          have hz : zero j = 1 := by simp [zero, show b j = 0 by omega]
          have orbit (m : ℕ) : zero (j + (m : ZMod p) * 2) = 1 := by
            induction m with
            | zero =>
              have hz0 : (↑(0 : ℕ) : ZMod p) = (0 : ZMod p) := Nat.cast_zero
              rw [hz0, zero_mul, add_zero, hz]
            | succ k ih =>
              rw [Nat.cast_succ, add_mul, one_mul, ← add_assoc, periodic, ih]
          have allZero (i : ZMod p) : b i = 0 := by
            let x : ZMod p := (i - j) / 2
            have hx : j + (x.val : ZMod p) * 2 = i := by
              rw [ZMod.natCast_zmod_val, div_mul_cancel₀ _ htwo]
              abel
            have hc := orbit x.val
            rw [hx] at hc
            by_contra hh
            simp [zero, hh] at hc
          have hj := rows j
          simp [allZero j, allZero (j - 1)] at hj
          omega
      intro j
      exact (term_eq_of_sum_eq (f := fun _ => 1) (fun i => by have := hpos i; omega)
        (by rw [hone, hb]) j).symm

end Two020
