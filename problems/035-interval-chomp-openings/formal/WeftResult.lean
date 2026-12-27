import WeftProof01
import WeftProof02
import WeftProof03
import WeftProof04
import WeftProof05
import WeftProof06
import WeftProof07
import WeftProof08
import WeftProof09
import WeftProof10
import WeftProof11
import WeftProof12
import WeftProof13
import WeftProof14
import WeftProof15
import WeftProof16
import WeftProof17
namespace Interval.Rotor.Weft
set_option maxHeartbeats 2000000
theorem swept {a : Nat} (k : Nat) (g : Range k a) : Rows family k (k+2) ones := by
  rcases range_split g with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact sweep01
  · exact sweep02
  · exact sweep03
  · exact sweep04
  · exact sweep05
  · exact sweep06
  · exact sweep07
  · exact sweep08
  · exact sweep09
  · exact sweep10
  · exact sweep11
  · exact sweep12
  · exact sweep13
  · exact sweep14
  · exact sweep15
  · exact sweep16
  · exact sweep17
theorem exactOpening {a : Nat} (lo : 22≤a) (hi : a≤52) (even : a%2=0) (x : Nat) :
    JournalSix.opening a 6 x ↔ x=16*a-26 := by
  have s : Size a := ⟨lo,hi,even⟩
  exact Gate.opening s (recurrence s labels swept) labels x
#print axioms swept
#print axioms exactOpening
end Interval.Rotor.Weft
