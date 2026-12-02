import IsoSource

namespace Design16.Halving
open Finset
set_option maxRecDepth 12000

private theorem bad_absent : (33339 : Mask) ∉ publishedA.moved ++ publishedB.moved := by decide +kernel

private theorem bad_not_in_published : ofMask 33339 ∉ hostOf 33341 33847 := by
  change ofMask 33339 ∉ rowOrbit publishedA ∪ rowOrbit publishedB
  rw [realizes validPublishedA,realizes validPublishedB,←decode_append]
  intro yes
  obtain ⟨m,hm,eq⟩ := mem_image.mp yes
  have same : m = (33339 : Mask) := ofMask_inj eq
  exact bad_absent (same ▸ List.mem_toFinset.mp hm)

private theorem bad_in_mutated : ofMask 33339 ∈ hostOf 33339 33847 := by
  apply mem_union_left
  apply mem_image.mpr
  refine ⟨((0 : Fin 5), (0 : Point)), mem_univ _, ?_⟩
  have e : pointImage ((0 : Fin 5), (0 : Point)) = id := by funext p; fin_cases p <;> decide
  simp [e]

theorem wrong_host_differs : hostOf 33339 33847 ≠ hostOf 33341 33847 := by
  intro h
  exact bad_not_in_published (h ▸ bad_in_mutated)

end Design16.Halving
#print axioms Design16.Halving.wrong_host_differs
