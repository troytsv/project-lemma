import Raw
import Sound
import Width

namespace ChartOne

private theorem everyLine (r : PrimeChart.Form) (hr : r ∈ ChartProof.rows) :
    ChartProof.LineOK r := by
  refine ⟨ChartWidth.width r hr, ?_⟩
  by_cases h : ChartProof.pivot r = 0
  · exact Or.inl h
  · obtain ⟨i, hi, k, hk, rfl⟩ := ChartRaw.cover hr h
    apply ChartScale.lift hk
    apply ChartSound.ends ChartRaw.out_link
    rw [getElem!_pos ChartDirs.dirs i hi]
    exact List.getElem_mem hi

/-- Exactly the qualifying ordered pairs on the first chart, over every prime above 27. -/
theorem exact_chart {p : ℕ} [Fact p.Prime] (hp : 27 < p) (x y : ZMod p) :
    (let A : Finset (ZMod p) := {0,1,3,x,y}
     A.card = 5 ∧ (∀ a ∈ A, ∀ b ∈ A, ∀ c ∈ A, a+c = 2*b → a=b) ∧
       ((A ×ˢ A).image (fun q => 2*q.1 - q.2)).card ≤ 21) ↔
      (x,y) ∈ ChartProof.accepted p :=
  ChartProof.cover_with_checks hp ChartWidth.formsCard ChartWidth.bounds everyLine x y

#print axioms exact_chart

end ChartOne
