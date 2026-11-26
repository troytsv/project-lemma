import SixSecondCheck0
import SixSecondCheck1
import SixSecondCheck2
import SixSecondCheck3
import SixSecondCheck4
import SixSecondCheck5
import SixSecondCheck6
import SixSecondCheck7
import SixSecondCheck8
import SixSecondCheck9
import SixSecondCheck10
import SixSecondCheck11
import SixSecondCheck12
import SixSecondCheck13
import SixSecondCheck14
import SixSecondCheck15
import SixSecondCheck16
import SixSecondCheck17
import SixSecondCheck18
namespace CoverForty.SixSecond
open SixPacking
theorem checked (i : Nat) (hi : i < 1153) :
    (program i).Valid codes 8 terminal actions state i := by
  have tables : ∀ q : Fin 73, ∀ r : Fin 16, let j := q.val*16+r.val
      j < 1153 → (program j).Valid codes 8 terminal actions state j := by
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
    · exact checked31
    · exact checked32
    · exact checked33
    · exact checked34
    · exact checked35
    · exact checked36
    · exact checked37
    · exact checked38
    · exact checked39
    · exact checked40
    · exact checked41
    · exact checked42
    · exact checked43
    · exact checked44
    · exact checked45
    · exact checked46
    · exact checked47
    · exact checked48
    · exact checked49
    · exact checked50
    · exact checked51
    · exact checked52
    · exact checked53
    · exact checked54
    · exact checked55
    · exact checked56
    · exact checked57
    · exact checked58
    · exact checked59
    · exact checked60
    · exact checked61
    · exact checked62
    · exact checked63
    · exact checked64
    · exact checked65
    · exact checked66
    · exact checked67
    · exact checked68
    · exact checked69
    · exact checked70
    · exact checked71
    · exact checked72
  have eq : i/16*16 + i%16 = i := by omega
  have h := tables ⟨i/16,by omega⟩ ⟨i%16,by omega⟩
  simpa only [eq] using h (eq.symm ▸ hi)
end CoverForty.SixSecond
