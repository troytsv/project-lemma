module

public import Lemma040.C16Check
public import Lemma040.C16Data

@[expose] public section

namespace Capacity16
set_option autoImplicit false

/-- The ordinary target (without the one-point improvement at 13). -/
def ordinary (k : Nat) : Nat :=
  31*k/9 - (if k%27 ∈ [3,7,8,9,12,13,14,18,19,23,24,25] then 1 else 0)

def good (k : Nat) : Bool := fit k (ordinary k) letters (seed k)

/- Both finite alphabets are checked including the diagonal. The common
   alphabet handles every mixed old/new pair in all future extensions. -/
set_option maxHeartbeats 2000000 in
theorem shared_clash : clash letters = true := by decide +kernel

set_option maxHeartbeats 2000000 in
theorem packet_fit : fit 27 93 letters packet = true := by decide +kernel

set_option maxHeartbeats 2000000 in
theorem last_fit : good 29 = true := by decide +kernel

set_option maxHeartbeats 2000000 in
theorem special_clash : clash specialTypes = true := by decide +kernel

set_option maxHeartbeats 2000000 in
theorem special_fit : fit 13 44 specialTypes special = true := by decide +kernel

end Capacity16
