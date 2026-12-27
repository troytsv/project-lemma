import WeftScan
import WeftStart
namespace Interval.Rotor.Weft
set_option maxHeartbeats 5000000
def family (k : Nat) : Matrix := match k with
  | 1 => B01
  | 2 => B02
  | 3 => B03
  | 4 => B04
  | 5 => B05
  | 6 => B06
  | 7 => B07
  | 8 => B08
  | 9 => B09
  | 10 => B10
  | 11 => B11
  | 12 => B12
  | 13 => B13
  | 14 => B14
  | 15 => B15
  | 16 => B16
  | _ => B17
theorem range_split {a k : Nat} (v : Range k a) : k=1 ∨ k=2 ∨ k=3 ∨ k=4 ∨ k=5 ∨ k=6 ∨ k=7 ∨ k=8 ∨ k=9 ∨ k=10 ∨ k=11 ∨ k=12 ∨ k=13 ∨ k=14 ∨ k=15 ∨ k=16 ∨ k=17 := by
  obtain ⟨_,l,h⟩ := v
  change k ≤ if a<28 then 16 else 17 at h
  split at h <;> omega
theorem labels {a : Nat} (k : Nat) (g : Range k a) : Opens (family k) k := by
  rcases range_split g with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact opens01
  · exact opens02
  · exact opens03
  · exact opens04
  · exact opens05
  · exact opens06
  · exact opens07
  · exact opens08
  · exact opens09
  · exact opens10
  · exact opens11
  · exact opens12
  · exact opens13
  · exact opens14
  · exact opens15
  · exact opens16
  · exact opens17
#print axioms labels
end Interval.Rotor.Weft
