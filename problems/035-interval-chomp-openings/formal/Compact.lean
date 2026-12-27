import Chart

namespace Five
open CheckGame

set_option maxHeartbeats 3500000 in
theorem certified : verified game labels := by
  unfold verified
  change (_ && _) = true
  rw [Bool.and_eq_true]
  constructor <;> rw [every,Bool.and_eq_true] <;> constructor <;> decide +kernel

def test (c q : Nat) :=
  !closed c q ||
  ((List.range 5).all (fun i => label labels (child c q i) != 0) &&
  (((List.range 5).all fun i => label labels (child c q i) != 1) == small c q))

set_option maxHeartbeats 2500000 in
theorem ports : (List.range 8).all (fun c => (List.range 64).all (test c)) := by decide +kernel

end Five

