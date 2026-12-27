import Eight29Piece
import Eight29Library
import Eight29Sheet120
namespace Eight29.Proof
set_option maxHeartbeats 0
set_option maxRecDepth 100000
theorem head120 : header library 120 L120=true := by decide +kernel
theorem run120_0 : piece library 120 L120 65536 786489=true := by decide +kernel
theorem run120_1 : piece library 120 L120 786489 983462=true := by decide +kernel
theorem run120_2 : piece library 120 L120 983462 1114316=true := by decide +kernel
theorem run120_3 : piece library 120 L120 1114316 1245507=true := by decide +kernel
theorem run120_4 : piece library 120 L120 1245507 1507335=true := by decide +kernel
theorem run120_5 : piece library 120 L120 1507335 2490396=true := by decide +kernel
theorem run120_6 : piece library 120 L120 2490396 3801088=true := by decide +kernel
theorem head121 : header library 121 L121=true := by decide +kernel
theorem run121_0 : piece library 121 L121 65536 917622=true := by decide +kernel
theorem run121_1 : piece library 121 L121 917622 1179664=true := by decide +kernel
theorem run121_2 : piece library 121 L121 1179664 1638427=true := by decide +kernel
theorem run121_3 : piece library 121 L121 1638427 3801088=true := by decide +kernel
theorem head122 : header library 122 L122=true := by decide +kernel
theorem run122_0 : piece library 122 L122 65536 786488=true := by decide +kernel
end Eight29.Proof
