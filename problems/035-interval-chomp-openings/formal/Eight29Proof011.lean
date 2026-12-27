import Eight29Piece
import Eight29Library
import Eight29Sheet040
namespace Eight29.Proof
set_option maxHeartbeats 0
set_option maxRecDepth 100000
theorem head40 : header library 40 L40=true := by decide +kernel
theorem run40_0 : piece library 40 L40 65536 917556=true := by decide +kernel
theorem run40_1 : piece library 40 L40 917556 1179695=true := by decide +kernel
theorem run40_2 : piece library 40 L40 1179695 1376326=true := by decide +kernel
theorem run40_3 : piece library 40 L40 1376326 2162693=true := by decide +kernel
theorem run40_4 : piece library 40 L40 2162693 3801088=true := by decide +kernel
theorem head41 : header library 41 L41=true := by decide +kernel
theorem run41_0 : piece library 41 L41 65536 917516=true := by decide +kernel
theorem run41_1 : piece library 41 L41 917516 1114162=true := by decide +kernel
theorem run41_2 : piece library 41 L41 1114162 1310744=true := by decide +kernel
theorem run41_3 : piece library 41 L41 1310744 1966116=true := by decide +kernel
theorem run41_4 : piece library 41 L41 1966116 3801088=true := by decide +kernel
theorem head42 : header library 42 L42=true := by decide +kernel
theorem run42_0 : piece library 42 L42 65536 852057=true := by decide +kernel
end Eight29.Proof
