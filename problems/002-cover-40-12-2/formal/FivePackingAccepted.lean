import FivePackingCheck0
import FivePackingCheck1
import FivePackingCheck2
import FivePackingCheck3
import FivePackingCheck4
import FivePackingCheck5

namespace CoverForty.FivePacking.Exact
open SmallCore Finset PackingSearch
set_option maxRecDepth 100000

theorem accepted (i : Nat) (hi : i < 1495) : (code i).Valid action state i := by
  have blocks : ∀ q : Fin 47, ∀ r : Fin 32, let k := q.val*32+r.val
      k < 1495 → (code k).Valid action state k := by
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
  have eq : i/32*32 + i%32 = i := by omega
  have h := blocks ⟨i/32,by omega⟩ ⟨i%32,by omega⟩
  simpa only [eq] using h (eq.symm ▸ hi)

theorem root_refuted : ¬ State (state 1494).chosen (state 1494).live :=
  program_sound action state code accepted 1494 (by decide)

#print axioms root_refuted
end CoverForty.FivePacking.Exact
