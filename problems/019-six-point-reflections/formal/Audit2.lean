import Chart2
import Controls2

namespace ChartAuditTwo
open ChartSolve Finset
attribute [local irreducible] Proof2.rows Phys2.forms

theorem physical_cover {p : ℕ} [Fact p.Prime] (hp : 22 < p) (x y : ZMod p)
    (A : Finset (ZMod p)) (hA : A = {0,1,x,x+2,y}) (hc : A.card = 5)
    (hf : ∀ a ∈ A, ∀ b ∈ A, ∀ c ∈ A, a+c = 2*b → a=b)
    (hs : ((A ×ˢ A).image (fun q => 2*q.1-q.2)).card ≤ 21) :
    ∃ r ∈ Proof2.rows, ∃ s ∈ Proof2.rows, det r s ≠ 0 ∧
      x = (numeratorX r s : ZMod p) / (det r s : ZMod p) ∧
      y = (numeratorY r s : ZMod p) / (det r s : ZMod p) := by
  subst A
  have h := (ChartTwo.exact_chart hp x y).mp ⟨hc,hf,hs⟩
  have hraw : (x,y) ∈ Proof2.rawCandidates p := (mem_filter.mp h).1
  obtain ⟨⟨r,s⟩,hrs,hxy⟩ := mem_image.mp hraw
  obtain ⟨hm,hd⟩ := mem_filter.mp hrs
  obtain ⟨hr,hs'⟩ := mem_product.mp hm
  exact ⟨r,hr,s,hs',hd,(congrArg Prod.fst hxy).symm,(congrArg Prod.snd hxy).symm⟩

local instance : Fact (Nat.Prime 23) := ⟨by decide⟩
local instance : Fact (Nat.Prime 29) := ⟨by decide⟩
local instance : Fact (Nat.Prime 31) := ⟨by decide⟩

theorem boundary23 : ((4,9) : ZMod 23 × ZMod 23) ∈ Proof2.accepted 23 := by
  apply (ChartTwo.exact_chart (by decide : 22 < 23) 4 9).mp
  have h := ChartControls2.modular_23_4_9
  exact ⟨h.1,h.2.1,h.2.2.le.trans (by decide)⟩

theorem accepts : ((8,3) : ZMod 29 × ZMod 29) ∈ Proof2.accepted 29 := by
  apply (ChartTwo.exact_chart (by decide : 22 < 29) 8 3).mp
  have h := ChartControls2.modular_29_8_3
  exact ⟨h.1,h.2.1,h.2.2.le⟩

theorem rejects : ((6,9) : ZMod 29 × ZMod 29) ∉ Proof2.accepted 29 := by
  intro hm
  have h := (ChartTwo.exact_chart (by decide : 22 < 29) 6 9).mpr hm
  have hs : (Phys2.reflections (Phys2.physical (6 : ZMod 29) 9)).card ≤ 21 := h.2.2
  rw [ChartControls2.false_29_6_9.2.2] at hs
  exact (by decide : ¬ 22 ≤ 21) hs

theorem accepts31 : ((5,21) : ZMod 31 × ZMod 31) ∈ Proof2.accepted 31 := by
  apply (ChartTwo.exact_chart (by decide : 22 < 31) 5 21).mp
  have h := ChartControls2.modular_31_5_21
  exact ⟨h.1,h.2.1,h.2.2.le.trans (by decide)⟩

theorem altered_witness :
    let r := Data2.sub Data2.outList[0]! Data2.outList[4]!
    Data2.localCheck r 576 = true ∧ Data2.localCheck r 1 = false := by decide +kernel

#print axioms ChartTwo.exact_chart
#print axioms physical_cover
#print axioms boundary23
#print axioms accepts
#print axioms rejects
#print axioms accepts31
#print axioms altered_witness

end ChartAuditTwo
