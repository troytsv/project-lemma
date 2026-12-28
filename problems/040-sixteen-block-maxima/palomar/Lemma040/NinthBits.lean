module

public import Lemma040.Sound

@[expose] public section

namespace Ninth
open Column

/-- Guard bits of all transversals of size at least four. -/
def baseFour : List Nat → Nat
  | [] => (half * ones 16) &&& flags (List.replicate 16 1) 4
  | m :: ms => touch m &&& baseFour ms

/-- Bitwise OR makes duplicate entries harmless. -/
def marks : List Nat → Nat
  | [] => 0
  | y :: ys => ((1 : Nat) <<< index y) ||| marks ys

/-- All selected masks must either reach the threshold or be listed. -/
def covers (ms p : List Nat) (d : Nat) (out : List Nat) : Bool :=
  let base := baseFour ms
  base &&& (flags p d ||| marks out) == base

theorem baseFour_bit (ms : List Nat) (x : Nat) (hx : x < 2^16) :
    (baseFour ms).testBit (index x) = true ↔
      4 ≤ count x ∧ ∀ m ∈ ms, intersects x m := by
  induction ms with
  | nil =>
    rw [baseFour, Nat.testBit_and, all_guard x hx, Bool.true_and,
      flag _ _ _ (by decide) hx (by decide) (by decide)]
    simp [count]
  | cons m ms ih =>
    rw [baseFour, Nat.testBit_and, Bool.and_eq_true, ih]
    have h : (touch m).testBit (index x) = true ↔ intersects x m :=
      common x m 16 hx (Nat.le_refl 16)
    rw [h, List.forall_mem_cons]
    exact ⟨fun ⟨a,b,c⟩ => ⟨b,a,c⟩, fun ⟨b,a,c⟩ => ⟨a,b,c⟩⟩

theorem marks_bit (out : List Nat) (x : Nat) :
    (marks out).testBit (index x) = true ↔ x ∈ out := by
  induction out with
  | nil => simp [marks]
  | cons y ys ih =>
    have h : index y = index x ↔ x = y := by unfold index; omega
    rw [marks, Nat.testBit_or, Bool.or_eq_true, Nat.shiftLeft_eq, Nat.one_mul,
      Nat.testBit_two_pow, decide_eq_true_eq, h, ih, List.mem_cons]

theorem covers_sound (ms p : List Nat) (d : Nat) (out : List Nat)
    (len : p.length = 16) (hs : p.sum < half) (hd : d ≤ half)
    (ok : covers ms p d out = true) (x : Nat) (hx : x < 2^16)
    (sz : count x = 4) (hits : ∀ m ∈ ms, intersects x m)
    (low : cost p x < d) : x ∈ out := by
  have top := (baseFour_bit ms x hx).mpr ⟨Nat.le_of_eq sz.symm, hits⟩
  have e : baseFour ms &&& (flags p d ||| marks out) = baseFour ms := eq_of_beq ok
  have point := congrArg (fun w => Nat.testBit w (index x)) e
  simp only [Nat.testBit_and, top, Bool.true_and, Nat.testBit_or, Bool.or_eq_true,
    flag p d x len hx hs hd, marks_bit] at point
  exact point.resolve_left (Nat.not_le_of_gt low)

end Ninth
