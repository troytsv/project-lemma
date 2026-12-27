import TinyFiveLocal
namespace Interval.Rotor.Verify

theorem stitch {p : Nat → Bool} {start n : Nat}
    (left : every p start = true)
    (right : every (fun i => p (start+i)) n = true) : every p (start+n) = true := by
  induction n with
  | zero => exact left
  | succ n ih =>
    rw [every,Bool.and_eq_true] at right
    rw [Nat.add_succ,every,Bool.and_eq_true]
    exact ⟨right.1,ih right.2⟩
#print axioms stitch
end Interval.Rotor.Verify

