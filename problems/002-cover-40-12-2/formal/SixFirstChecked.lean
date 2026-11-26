import SixFirstCheck0
import SixFirstCheck1
import SixFirstCheck2
import SixFirstCheck3
import SixFirstCheck4
import SixFirstCheck5
import SixFirstCheck6
import SixFirstCheck7
namespace CoverForty.SixFirst
open SixPacking
theorem checked (i : Nat) (hi : i < 493) :
    (program i).Valid codes 8 terminal actions state i := by
  have tables : ∀ q : Fin 31, ∀ r : Fin 16, let j := q.val*16+r.val
      j < 493 → (program j).Valid codes 8 terminal actions state j := by
    intro q
    fin_cases q
    · exact checked0
    · exact checked1
    · exact checked2
    · exact checked3
    · exact checked4
    · exact checked5
    · exact checked6
    · exact checked7
    · exact checked8
    · exact checked9
    · exact checked10
    · exact checked11
    · exact checked12
    · exact checked13
    · exact checked14
    · exact checked15
    · exact checked16
    · exact checked17
    · exact checked18
    · exact checked19
    · exact checked20
    · exact checked21
    · exact checked22
    · exact checked23
    · exact checked24
    · exact checked25
    · exact checked26
    · exact checked27
    · exact checked28
    · exact checked29
    · exact checked30
  have eq : i/16*16 + i%16 = i := by omega
  have h := tables ⟨i/16,by omega⟩ ⟨i%16,by omega⟩
  simpa only [eq] using h (eq.symm ▸ hi)
end CoverForty.SixFirst
