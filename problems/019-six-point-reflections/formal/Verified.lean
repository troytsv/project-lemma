import Classification
import Scan29
import Scan31
import Scan37
import Scan41
import Scan43
import Scan47
import Scan53
import Scan59
import Scan61
import Scan67
import Scan71
import Scan73
import Scan79
import Scan83
import Scan89
import Scan97
import Scan101
import Scan103
import Scan107
import Scan109
import Scan113
import Scan127
import Scan131
import Scan137
import Scan139
import Scan149
import Scan151
import Scan157
import Scan163
import Scan167
import Scan173
import Scan179
import Scan181
import Scan191
import Scan193
import Scan197
import Scan199
import Scan211

namespace Scan019
private def casesChecked : List ℕ :=
  [29,31,37,41,43,47,53,59,61,67,71,73,79,
   83,89,97,101,103,107,109,113,127,131,137,139,149,
   151,157,163,167,173,179,181,191,193,197,199,211]

private theorem between : ((List.range' 29 188).filter fun n => decide n.Prime) = casesChecked := by
  decide +kernel

private theorem each : ∀ p ∈ casesChecked, Checked p := by
  simp only [casesChecked, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact ⟨checked29,checked31,checked37,checked41,checked43,checked47,checked53,
    checked59,checked61,checked67,checked71,checked73,checked79,checked83,
    checked89,checked97,checked101,checked103,checked107,checked109,checked113,
    checked127,checked131,checked137,checked139,checked149,checked151,checked157,
    checked163,checked167,checked173,checked179,checked181,checked191,checked193,
    checked197,checked199,checked211⟩

theorem verified : Classification019.Verified := by
  intro q hq hlo hhi
  apply each
  rw [← between]
  exact List.mem_filter.mpr ⟨List.mem_range'_1.mpr (by omega), decide_eq_true hq⟩

#print axioms verified
end Scan019
