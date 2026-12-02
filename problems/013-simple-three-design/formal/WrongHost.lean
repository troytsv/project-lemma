import HalvingMasks

namespace Design16.Halving
set_option maxRecDepth 12000

private def test : List Mask :=
  [19, 67, 515, 2051, 4099, 16387, 32771, 13, 133, 16389, 32773, 265, 521, 4105, 16393,
    32777, 49, 81, 145, 273, 16401, 545, 4129, 2113, 4161, 385, 4353]

/-- Replace point 2 by 1 in Chee's first starter, preserving its size. -/
theorem wrong_starter_fails : countWithin (decode test.toFinset) (ofMask 33339) % 2 = 1 := by
  rw [countMasks_spec, listCount_spec _ (by decide +kernel)]
  decide +kernel

#print axioms wrong_starter_fails
end Design16.Halving
