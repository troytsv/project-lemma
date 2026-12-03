import UnbalancedData
namespace Design16.Unbalanced

set_option maxRecDepth 20000
set_option maxHeartbeats 100000000
set_option cbv.maxSteps 5000000
set_option cbv.warning false

theorem scan_late : ([7, 8, 9, 10, 11, 12, 13, 14, 15] : List (Fin 16)).all checkFrom = true := by
  decide_cbv

end Design16.Unbalanced
