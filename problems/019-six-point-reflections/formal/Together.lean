import Chart1
import Chart2

namespace BothCharts

/-- Simultaneous coverage of both normalized five-point charts at their common primes. -/
theorem normalized {p : ℕ} [Fact p.Prime] (hp : 27 < p) (x y u v : ZMod p) :
    (ChartProof.Small x y ↔ (x,y) ∈ ChartProof.accepted p) ∧
    (Proof2.Small u v ↔ (u,v) ∈ Proof2.accepted p) :=
  ⟨ChartOne.exact_chart hp x y, ChartTwo.exact_chart (by omega) u v⟩

#print axioms normalized

end BothCharts
