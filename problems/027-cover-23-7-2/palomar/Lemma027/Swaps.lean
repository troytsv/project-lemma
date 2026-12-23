module

public import Lemma027.Pricing

@[expose] public section

namespace SmallSeven.Machine

theorem numBits {x y : Nat} (hx : x < 32768) (hy : y < 32768)
    (bits : ∀ j < 15, x.testBit j = y.testBit j) : x = y := by
  apply Nat.eq_of_testBit_eq; intro j
  by_cases hj : j < 15
  · exact bits j hj
  have t : 32768 ≤ 2^j := Nat.pow_le_pow_right (n:=2) (by decide) (show 15 ≤ j by omega)
  rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hx t), Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hy t)]

theorem rowSmall (w i : Nat) : row w i < 32768 :=
  Nat.and_lt_two_pow _ (show (32767:Nat) < 2^15 by decide)

theorem rowBit (w i : Nat) {j : Nat} (h : j < 15) :
    (row w i).testBit j = w.testBit (16*i+j) := by
  rw [row,Nat.testBit_and,bitOnes h,Bool.and_true,Nat.testBit_shiftRight]

theorem bitMove {m w d i s a b : Nat} (ab : a < b)
    (src : m.testBit i = true ↔ s = a)
    (dst : (m <<< d).testBit i = true ↔ s = b) :
    (exch w m d).testBit i =
      if s = a then w.testBit (d+i) else if s = b then w.testBit (i-d) else w.testBit i := by
  unfold exch
  dsimp only
  rw [Nat.testBit_xor,Nat.testBit_xor,Nat.shiftLeft_and_distrib,Nat.testBit_and,Nat.testBit_and,
    Nat.testBit_xor,Nat.testBit_shiftRight]
  by_cases ha : s = a
  · have h1 := src.mpr ha
    have h2 : (m <<< d).testBit i = false := Bool.eq_false_iff.mpr (fun e => by have := dst.mp e; omega)
    rw [h1,h2,ite_eq_left ha]
    cases w.testBit i <;> cases w.testBit (d+i) <;> simp
  have h1 : m.testBit i = false := Bool.eq_false_iff.mpr (fun e => ha (src.mp e))
  rw [h1]
  by_cases hb : s = b
  · have h2 := dst.mpr hb
    have le : i ≥ d := by
      have hh := h2; rw [Nat.testBit_shiftLeft,Bool.and_eq_true,decide_eq_true_eq] at hh
      exact hh.1
    rw [h2,Nat.testBit_shiftLeft,Nat.testBit_xor,Nat.testBit_shiftRight, Nat.add_sub_of_le le]
    simp only [show b ≠ a by omega,hb,le,↓reduceIte,decide_true]
    cases w.testBit i <;> cases w.testBit (i-d) <;> simp
  have h2 : (m <<< d).testBit i = false := Bool.eq_false_iff.mpr (fun e => hb (dst.mp e))
  simp [h2,ha,hb]

theorem moveTwice (a b d : Nat) : (a <<< b) <<< d = a <<< (b+d) := by
  rw [Nat.shiftLeft_eq,Nat.shiftLeft_eq,Nat.shiftLeft_eq,Nat.pow_add,Nat.mul_assoc]

theorem srcRow {a i j : Nat} (hj : j < 15) :
    ((32767:Nat) <<< (16*a)).testBit (16*i+j) = true ↔ i = a := by
  change (((2:Nat)^15-1) <<< (16*a)).testBit (16*i+j) = true ↔ i = a
  rw [Nat.testBit_shiftLeft,Bool.and_eq_true,Nat.testBit_two_pow_sub_one,
      decide_eq_true_eq,decide_eq_true_eq]
  omega

theorem movedRow (w : Nat) {a b : Nat} (ab : a < b) (i : Nat) :
    row (exch w (32767 <<< (16*a)) (16*(b-a))) i = row w (flip a b i) := by
  apply numBits (rowSmall _ _) (rowSmall _ _)
  intro j hj
  rw [rowBit _ _ hj,rowBit _ _ hj,bitMove (s:=i) ab (srcRow hj) (by
    rw [moveTwice,show 16*a+16*(b-a)=16*b by omega]; exact srcRow hj)]
  unfold flip
  by_cases u : i = a
  · simp [u,show 16*(b-a)+(16*a+j)=16*b+j by omega]
  by_cases v : i = b
  · simp [v,show 16*b+j-16*(b-a)=16*a+j by omega, show b ≠ a by omega]
  simp [u,v]

set_option maxRecDepth 2000 in
theorem stripeExact : ∀ i : Fin 368, stripe.testBit i.val = decide (i.val % 16 = 0) := by decide +kernel

theorem srcCol {a i j : Nat} (ha : a < 15) (hi : i < 23) (hj : j < 15) :
    (stripe <<< a).testBit (16*i+j) = true ↔ j = a := by
  have h := stripeExact ⟨16*i+j-a,by omega⟩
  rw [Nat.testBit_shiftLeft,show stripe.testBit (16*i+j-a) = decide ((16*i+j-a)%16 = 0) from h,
      Bool.and_eq_true,decide_eq_true_eq,decide_eq_true_eq]
  omega

theorem movedCol (w : Nat) {a b i j : Nat} (ab : a < b) (hb : b < 15) (hi : i < 23) (hj : j < 15) :
    (row (exch w (stripe <<< a) (b-a)) i).testBit j =
      (row w i).testBit (flip a b j) := by
  have ha : a < 15 := by omega
  rw [rowBit _ _ hj,rowBit _ _ (flip_lt ha hb hj),bitMove (s:=j) ab (srcCol ha hi hj) (by
    rw [moveTwice,Nat.add_sub_of_le (Nat.le_of_lt ab)]; exact srcCol hb hi hj)]
  unfold flip
  by_cases u : j = a
  · simp [u,show b-a+(16*i+a)=16*i+b by omega]
  by_cases v : j = b
  · simp [v,show 16*i+b-(b-a)=16*i+a by omega,show b ≠ a by omega]
  simp [u,v]

end SmallSeven.Machine
