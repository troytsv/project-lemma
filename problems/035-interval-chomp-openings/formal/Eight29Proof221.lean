import Eight29Piece
import Eight29Library
import Eight29Sheet314
namespace Eight29.Proof
set_option maxHeartbeats 0
set_option maxRecDepth 100000
theorem run314_12 : piece library 314 L314 1048791 1049489=true := by decide +kernel
theorem run314_13 : piece library 314 L314 1049489 1114330=true := by decide +kernel
theorem run314_14 : piece library 314 L314 1114330 1179889=true := by decide +kernel
theorem run314_15 : piece library 314 L314 1179889 1441814=true := by decide +kernel
theorem run314_16 : piece library 314 L314 1441814 3538948=true := by decide +kernel
theorem run314_17 : piece library 314 L314 3538948 3801088=true := by decide +kernel
theorem head315 : header library 315 L315=true := by decide +kernel
theorem run315_0 : piece library 315 L315 65536 393454=true := by decide +kernel
theorem run315_1 : piece library 315 L315 393454 524540=true := by decide +kernel
theorem run315_2 : piece library 315 L315 524540 590143=true := by decide +kernel
theorem run315_3 : piece library 315 L315 590143 655398=true := by decide +kernel
theorem run315_4 : piece library 315 L315 655398 656072=true := by decide +kernel
theorem run315_5 : piece library 315 L315 656072 721339=true := by decide +kernel
theorem run315_6 : piece library 315 L315 721339 722441=true := by decide +kernel
end Eight29.Proof
