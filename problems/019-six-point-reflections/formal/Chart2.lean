import DATA2
import Proof2

namespace ChartTwo

open Finset
set_option maxRecDepth 30000

private theorem out_link : Data2.outList.toFinset = Phys2.forms := by decide +kernel
private theorem bad_link : Data2.badList.toFinset = Phys2.forbidden := by decide +kernel

private theorem proj_agrees (r : Data2.W) : Proof2.proj r = Data2.proj r := by
  funext a
  by_cases h : r.2.2 = 0
  · simp [Proof2.proj, Data2.proj, h, PrimeChart.projectX, PrimeChart.scale, PrimeChart.sub, mul_comm]
  · simp [Proof2.proj, Data2.proj, h, PrimeChart.projectY, PrimeChart.scale, PrimeChart.sub, mul_comm]

private theorem row_facts (r : Data2.W) (hr : r ∈ Proof2.rows) : Data2.RowProps r := by
  obtain ⟨⟨a,b⟩, hab, rfl⟩ := mem_image.mp hr
  obtain ⟨ha,hb⟩ := mem_product.mp hab
  rw [← out_link, List.mem_toFinset] at ha hb
  exact Data2.row_props ha hb

private theorem everyLine (r : Data2.W) (hr : r ∈ Proof2.rows) : Proof2.LineOK r := by
  have h := (row_facts r hr).2
  unfold Proof2.LineOK
  rw [proj_agrees]
  rcases h with hp | ⟨b,hb,hz⟩ | ⟨hn,l,hw,he⟩
  · exact Or.inl hp
  · exact Or.inr (Or.inl ⟨b, by rwa [←bad_link, List.mem_toFinset], hz⟩)
  · refine Or.inr (Or.inr ⟨by rwa [←out_link], l, ?_, ?_⟩)
    · simpa only [←out_link, List.mem_toFinset] using hw
    · simpa only [←out_link, List.mem_toFinset] using he

/-- The second chart has a field-tested Cramer-intersection classifier for primes at least 23. -/
theorem exact_chart {p : ℕ} [Fact p.Prime] (hp : 22 < p) (x y : ZMod p) :
    (let A : Finset (ZMod p) := {0,1,x,x+2,y}
     A.card = 5 ∧ (∀ a ∈ A, ∀ b ∈ A, ∀ c ∈ A, a+c = 2*b → a=b) ∧
       ((A ×ˢ A).image (fun q => 2*q.1-q.2)).card ≤ 21) ↔
      (x,y) ∈ Proof2.accepted p :=
  Proof2.cover_with_checks hp (by rw [←out_link]; exact Data2.out_card)
    (fun r hr => (row_facts r hr).1) everyLine x y

#print axioms exact_chart

end ChartTwo
