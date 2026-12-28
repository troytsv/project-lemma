module

public import Lemma040.Transport

@[expose] public section

namespace Cov.Occ

open Transport

def swap (i j a : Nat) : Nat := if a = i then j else if a = j then i else a

theorem swap_bij {i j : Nat} (hi : i < 16) (hj : j < 16) :
    Transport.Bij (swap i j) := by
  have bound (a : Nat) (ha : a < 16) : swap i j a < 16 := by
    unfold swap
    split
    · exact hj
    split
    · exact hi
    exact ha
  have back (a : Nat) : swap i j (swap i j a) = a := by
    by_cases e : j = i
    · subst j
      by_cases h : a = i
      · subst a
        simp [swap]
      simp [swap, h]
    by_cases h : a = i
    · subst a
      simp [swap, e]
    by_cases k : a = j
    · subst a
      simp [swap, e]
    simp [swap, h, k]
  refine ⟨bound, ?_, fun a ha => ⟨swap i j a, bound a ha, back a⟩⟩
  intro a b _ _ eq
  exact (back a).symm.trans ((congrArg (swap i j) eq).trans (back b))

-- After discarding bits below j, the quotients have the same upper bits
-- and differ at the units bit.
private theorem clear_highest {x y j : Nat} (up : x.testBit j = true)
    (down : y.testBit j = false) (same : ∀ k, j < k → y.testBit k = x.testBit k) :
    y < x := by
  have halves : y / 2^j / 2 = x / 2^j / 2 := by
    apply Nat.eq_of_testBit_eq
    intro k
    rw [Nat.testBit_div_two, Nat.testBit_div_two,
      Nat.testBit_div_two_pow, Nat.testBit_div_two_pow]
    exact same _ (by omega)
  have even : y / 2^j % 2 = 0 :=
    (Nat.toNat_testBit y j).symm.trans (congrArg Bool.toNat down)
  have odd : x / 2^j % 2 = 1 :=
    (Nat.toNat_testBit x j).symm.trans (congrArg Bool.toNat up)
  apply Nat.lt_of_div_lt_div (c := 2^j)
  omega

theorem swap_strict {x i j : Nat} (bx : x < 2^16) (lt : i < j) (hj : j < 16)
    (lo : x.testBit i = false) (up : x.testBit j = true) :
    Transport.push (swap i j) x < x := by
  have hi := Nat.lt_trans lt hj
  have bij := swap_bij hi hj
  apply clear_highest up
  · have sent := sendBit bij x hi
    rw [show swap i j i = j by simp [swap]] at sent
    exact sent.symm.trans lo
  intro k hk
  by_cases bk : k < 16
  · have fix : swap i j k = k := by
      have h : k ≠ i := by omega
      have g : k ≠ j := by omega
      simp [swap, h, g]
    have sent := sendBit bij x bk
    rw [fix] at sent
    exact sent.symm
  have by' : push (swap i j) x < 2^16 := Transport.below _
  have le := Nat.pow_le_pow_right (n := 2) (by decide) (Nat.le_of_not_gt bk)
  rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le by' le),
    Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le bx le)]

end Cov.Occ
