import HalvingExhaust
namespace Design16.Halving
set_option maxRecDepth 12000
set_option maxHeartbeats 8000000
def testMasks : List Mask := [7, 19, 21, 25, 26, 273, 280]
theorem actualTriples : ∀ t ∈ testMasks, (ofMask t.val).card = 3 := by
  have h : testMasks.all (fun t => decide ((ofMask t.val).card = 3)) = true := by decide +kernel
  exact fun t ht => of_decide_eq_true (List.all_eq_true.mp h t ht)
end Design16.Halving
