import Physical
import Small
import Strip

namespace PetersenGap

/-- Every odd outer order at least nine times the odd inner step is covered. -/
theorem odd_strip_family (n k : ℕ) (hk : 3 ≤ k) (hko : Odd k)
    (hn : 9*k ≤ n) (hno : Odd n) :
    IsLeast {q | HasGapLabeling (petersen n k) q} 3 := by
  obtain ⟨w,hw,ha⟩ := strip_exists hk hko
  obtain ⟨a,hn'⟩ := hno
  obtain ⟨b,hk'⟩ := hko
  have hlen : n = 9*k + 2*(a-(9*b+4)) := by omega
  obtain ⟨v,hv,_⟩ := extend (by omega : 0<k) (by omega : 3*k+2 ≤ 9*k) w hw ha (a-(9*b+4))
  exact exact_of_goodWord (by omega) (by omega) ⟨a,hn'⟩ (hlen ▸ hv)

/-- The three fixed odd steps have no remaining admissible odd outer orders. -/
theorem fixed_odd_steps (n k : ℕ) (hstep : k=3 ∨ k=5 ∨ k=7)
    (hn : 2*k<n) (ho : Odd n) :
    IsLeast {q | HasGapLabeling (petersen n k) q} 3 := by
  have hk : 0<k := by rcases hstep with h | h | h <;> omega
  have h : ∃ w, GoodWord n k w := by
    rcases hstep with rfl | rfl | rfl
    · exact fixed3 n ho hn
    · exact fixed5 n ho hn
    · exact fixed7 n ho hn
  obtain ⟨w,hw⟩ := h
  exact exact_of_goodWord hk hn ho hw

end PetersenGap
