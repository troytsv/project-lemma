import Chart1
import ChartControls

namespace ChartAudit

open ChartSolve Finset
attribute [local irreducible] ChartProof.rows ChartPhys.forms

/-- A literal physical input yields two actual collision rows and their unique coordinates. -/
theorem physical_cover {p : ℕ} [Fact p.Prime] (hp : 27 < p) (x y : ZMod p)
    (A : Finset (ZMod p)) (hA : A = {0,1,3,x,y}) (hc : A.card = 5)
    (hf : ∀ a ∈ A, ∀ b ∈ A, ∀ c ∈ A, a+c = 2*b → a=b)
    (hs : ((A ×ˢ A).image (fun q => 2*q.1-q.2)).card ≤ 21) :
    ∃ r ∈ ChartProof.rows, ∃ s ∈ ChartProof.rows, det r s ≠ 0 ∧
      x = (numeratorX r s : ZMod p) / (det r s : ZMod p) ∧
      y = (numeratorY r s : ZMod p) / (det r s : ZMod p) := by
  subst A
  have h := (ChartOne.exact_chart hp x y).mp ⟨hc,hf,hs⟩
  have hraw : (x,y) ∈ ChartProof.rawCandidates p := (mem_filter.mp h).1
  obtain ⟨⟨r,s⟩,hrs,hxy⟩ := mem_image.mp hraw
  obtain ⟨hm,hd⟩ := mem_filter.mp hrs
  obtain ⟨hr,hs'⟩ := mem_product.mp hm
  exact ⟨r,hr,s,hs',hd,(congrArg Prod.fst hxy).symm,(congrArg Prod.snd hxy).symm⟩

local instance : Fact (Nat.Prime 29) := ⟨by decide⟩
local instance : Fact (Nat.Prime 31) := ⟨by decide⟩

theorem accepts29 : ((7,10) : ZMod 29 × ZMod 29) ∈ ChartProof.accepted 29 := by
  apply (ChartOne.exact_chart (by decide : 27 < 29) 7 10).mp
  have h := ChartControls.modular_29_7_10
  exact ⟨h.1,h.2.1,h.2.2.le⟩

theorem rejects29 : ((8,9) : ZMod 29 × ZMod 29) ∉ ChartProof.accepted 29 := by
  intro hm
  have h := (ChartOne.exact_chart (by decide : 27 < 29) 8 9).mpr hm
  have hs : (ChartPhys.reflections (ChartPhys.physical (8 : ZMod 29) 9)).card ≤ 21 := h.2.2
  rw [ChartControls.modular_29_8_9.2.2] at hs
  exact (by decide : ¬ 22 ≤ 21) hs

theorem accepts31 : ((7,12) : ZMod 31 × ZMod 31) ∈ ChartProof.accepted 31 := by
  apply (ChartOne.exact_chart (by decide : 27 < 31) 7 12).mp
  have h := ChartControls.modular_31_7_12
  exact ⟨h.1,h.2.1,h.2.2.le.trans (by decide)⟩

/-- Replacing a large-image certificate by a false in-range forbidden witness fails. -/
theorem altered_witness : ChartDirs.check 60032 = true ∧ ChartDirs.check 60033 = false := by
  decide +kernel

#print axioms ChartOne.exact_chart
#print axioms physical_cover
#print axioms accepts29
#print axioms rejects29
#print axioms accepts31
#print axioms ChartControls.integer_7_10
#print axioms altered_witness

end ChartAudit
