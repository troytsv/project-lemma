module

public import Lemma027.Reckon

@[expose] public section

namespace SmallSeven.Machine

theorem bitAll {p : Nat} (hp : p < 32768) : allBits.testBit p = true := by
  simp only [allBits,Nat.shiftLeft_eq,Nat.one_mul,Nat.testBit_two_pow_sub_one,decide_eq_true hp]

theorem bitOnes {j : Nat} (hj : j < 15) : (32767:Nat).testBit j = true := by
  change ((2:Nat)^15-1).testBit j = true
  rw [Nat.testBit_two_pow_sub_one]; exact decide_eq_true hj

theorem bitTile (i n p : Nat) :
    (tile i n <<< (1 <<< i)).testBit p = true ↔ p < 2^(i+n+1) ∧ p.testBit i = true := by
  induction n generalizing p with
  | zero =>
    simp only [tile,Nat.shiftLeft_eq 1,Nat.one_mul,Nat.testBit_shiftLeft,Bool.and_eq_true,
      decide_eq_true_eq,Nat.testBit_two_pow_sub_one,Nat.add_zero]
    constructor
    · intro h
      have hlt : p < 2^(i+1) := by rw [Nat.pow_succ]; omega
      exact ⟨hlt,Nat.testBit_of_two_pow_le_and_two_pow_add_one_gt h.1 hlt⟩
    intro h
    have hlo := Nat.ge_two_pow_of_testBit h.2
    rw [Nat.pow_succ] at h
    omega
  | succ n ih =>
    let a := tile i n
    let d := 2^(i+n+1)
    have sh (x k b : Nat) : (x <<< k) <<< b = (x <<< b) <<< k := by
      simp only [Nat.shiftLeft_eq,Nat.mul_assoc,Nat.mul_comm (2^k) (2^b)]
    rw [tile, Nat.shiftLeft_or_distrib, sh (tile i n), Nat.testBit_or, Bool.or_eq_true, ih,
      Nat.testBit_shiftLeft,Bool.and_eq_true,ih]
    simp only [Nat.shiftLeft_eq,Nat.one_mul,decide_eq_true_eq]
    rw [show i+(n+1)+1 = i+n+1+1 by omega, Nat.pow_succ 2 (i+n+1)]
    by_cases h : p < d
    · dsimp [d] at h
      simp [h, show ¬ p ≥ 2^(i+n+1) by omega, show p < 2^(i+n+1)*2 by omega]
    have hp : d+(p-d) = p := by omega
    have e : p.testBit i = (p-d).testBit i := by
      simpa only [d] using (congrArg (fun k => Nat.testBit k i) hp.symm).trans
        (Nat.testBit_two_pow_add_gt (show i < i+n+1 by omega) (p-d))
    dsimp [d] at h e
    rw [e]
    have hh : p - 2^(i+n+1) < 2^(i+n+1) ↔ p < 2^(i+n+1)*2 := by omega
    simp [h, hh, show p ≥ 2^(i+n+1) by omega]

theorem bitLane {i p : Nat} (hi : i < 15) (hp : p < 32768) :
    (lane i).testBit p = p.testBit i := by
  apply Bool.eq_iff_iff.mpr
  unfold lane
  rw [bitTile, show i+(14-i)+1 = 15 by omega]
  exact and_iff_right hp

theorem drop_true {u s p : Nat} :
    (dropMask u s).testBit p = true ↔ u.testBit p = true ∧ s.testBit p = false := by
  simp only [dropMask,Nat.testBit_xor,Nat.testBit_and]
  cases u.testBit p <;> cases s.testBit p <;> decide

theorem drop_sub {u s p : Nat} (h : dropMask u s = 0) (hu : u.testBit p = true) :
    s.testBit p = true := by
  cases e : s.testBit p with
  | true => rfl
  | false =>
    have he := drop_true.mpr ⟨hu,e⟩
    simp [h] at he

structure At (a : Hits) (p r : Nat) : Prop where
  one : a.one.testBit p = true ↔ r ≥ 1
  two : a.two.testBit p = true ↔ r ≥ 2
  three : a.three.testBit p = true ↔ r ≥ 3
  four : a.four.testBit p = true ↔ r ≥ 4
  five : a.five.testBit p = true ↔ r ≥ 5

theorem At.base (p : Nat) : At zero p 0 := by
  constructor <;> simp [zero]

theorem At.next {u : Hits} {r p : Nat} (h : At u p r) (s : Nat) :
    At (add u s) p (r + (s.testBit p).toNat) := by
  constructor <;> simp only [add,Nat.testBit_or,Nat.testBit_and,Bool.or_eq_true,
    Bool.and_eq_true,h.one,h.two,h.three,h.four,h.five] <;>
    cases s.testBit p <;> simp <;> omega

theorem hitsAt {m p : Nat} (hp : p < 32768) {k : Nat} (hk : k ≤ 15) :
    At (hits m k) p (total (bit (m &&& p)) k) := by
  induction k with
  | zero => exact At.base p
  | succ k ih =>
    specialize ih (by omega)
    rw [hits,total,bit_prod]
    cases e : m.testBit k with
    | false =>
      have eb : bit m k = 0 := by simp [bit,e]
      simpa only [eb,Nat.zero_mul,Nat.add_zero,Bool.false_eq_true,↓reduceIte] using ih
    | true =>
      have eb : bit m k = 1 := by simp [bit,e]
      rw [eb, Nat.one_mul]
      simpa only [bit,↓reduceIte,bitLane (i:=k) hk hp] using ih.next (lane k)

theorem testMeet (m : Nat) {p : Nat} (hp : p < 32768) :
    At (hits m 15) p (meet m p) := hitsAt hp (Nat.le_refl _)

structure Rates (t : Tall) (p r : Nat) : Prop where
  five : At t.five p r
  six : t.six.testBit p = true ↔ r ≥ 6
  seven : t.seven.testBit p = true ↔ r ≥ 7
  eight : t.eight.testBit p = true ↔ r ≥ 8
  nine : t.nine.testBit p = true ↔ r ≥ 9

theorem sizes {p k : Nat} (hp : p < 32768) (hk : k ≤ 15) :
    Rates (tall k) p (total (bit p) k) := by
  induction k with
  | zero =>
    constructor
    · exact At.base _
    all_goals simp [total,tall]
  | succ k ih =>
    specialize ih (by omega)
    rw [total]
    constructor
    · simpa only [tall,bit,bitLane (i:=k) hk hp] using ih.five.next (lane k)
    all_goals
      simp only [tall,Nat.testBit_or,Nat.testBit_and,Bool.or_eq_true,Bool.and_eq_true,
          ih.five.five,ih.six,ih.seven,ih.eight,ih.nine,bitLane (i:=k) hk hp]
      unfold bit
      cases p.testBit k <;> simp <;> omega

theorem four_ok {p : Nat} (hp : p < 32768) (lo : count p = 4) :
    four.testBit p = true := by
  have e : meet 32767 p = 4 := by
    rw [← lo]
    exact tExt (by intro i hi; simp [bit,Nat.testBit_and,bitOnes hi])
  have a := testMeet 32767 hp
  apply drop_true.mpr
  exact ⟨a.four.mpr (by omega), Bool.eq_false_iff.mpr (fun h => by have := a.five.mp h; omega)⟩

theorem high_ok {p n : Nat} (hp : p < 32768) (lo : count p ≥ 5) (hi : count p ≤ n-5) :
    (dropMask (tall 15).five.five (oversized n (tall 15))).testBit p = true := by
  have a : Rates (tall 15) p (count p) := sizes hp (Nat.le_refl _)
  apply drop_true.mpr
  refine ⟨a.five.five.mpr lo,Bool.eq_false_iff.mpr ?_⟩
  intro h
  unfold oversized at h
  split at h
  · have := a.six.mp h; omega
  split at h
  · have := a.seven.mp h; omega
  split at h
  · have := a.eight.mp h; omega
  split at h
  · have := a.nine.mp h; omega
  simp at h

end SmallSeven.Machine
