import Eight29Piece
import Eight29Library
import Eight29Sheet000
namespace Eight29.Proof
set_option maxHeartbeats 0
set_option maxRecDepth 100000
theorem run26_2 : piece library 26 L26 1310733 2031623=true := by decide +kernel
theorem run26_3 : piece library 26 L26 2031623 3801088=true := by decide +kernel
theorem head27 : header library 27 L27=true := by decide +kernel
theorem run27_0 : piece library 27 L27 65536 524529=true := by decide +kernel
theorem run27_1 : piece library 27 L27 524529 852020=true := by decide +kernel
theorem run27_2 : piece library 27 L27 852020 1179814=true := by decide +kernel
theorem run27_3 : piece library 27 L27 1179814 1507364=true := by decide +kernel
theorem run27_4 : piece library 27 L27 1507364 2555906=true := by decide +kernel
theorem run27_5 : piece library 27 L27 2555906 3801088=true := by decide +kernel
theorem head28 : header library 28 L28=true := by decide +kernel
theorem run28_0 : piece library 28 L28 65536 458968=true := by decide +kernel
theorem run28_1 : piece library 28 L28 458968 720990=true := by decide +kernel
theorem run28_2 : piece library 28 L28 720990 1048758=true := by decide +kernel
theorem run28_3 : piece library 28 L28 1048758 1376261=true := by decide +kernel
end Eight29.Proof
