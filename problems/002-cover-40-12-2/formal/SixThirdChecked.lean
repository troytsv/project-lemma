import SixThirdCheck0
import SixThirdCheck1
import SixThirdCheck2
import SixThirdCheck3
import SixThirdCheck4
import SixThirdCheck5
import SixThirdCheck6
import SixThirdCheck7
namespace CoverForty.SixThird
theorem checked (i : Nat) (hi : i < 61) : (program i).Valid terminal actions state i := by
  have tables : ∀ q : Fin 8, ∀ r : Fin 8, let j := q.val*8+r.val
      j < 61 → (program j).Valid terminal actions state j := by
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
  have eq : i/8*8 + i%8 = i := by omega
  have h := tables ⟨i/8,by omega⟩ ⟨i%8,by omega⟩
  simpa only [eq] using h (eq.symm ▸ hi)
end CoverForty.SixThird
