import Eight29Piece
import Eight29Library
import Eight29Sheet000
namespace Eight29.Proof
set_option maxHeartbeats 0
set_option maxRecDepth 100000
theorem head14 : header library 14 L14=true := by decide +kernel
theorem run14_0 : piece library 14 L14 65536 2883592=true := by decide +kernel
theorem run14_1 : piece library 14 L14 2883592 3801088=true := by decide +kernel
theorem head22 : header library 22 L22=true := by decide +kernel
theorem run22_0 : piece library 22 L22 65536 3801088=true := by decide +kernel
theorem head23 : header library 23 L23=true := by decide +kernel
theorem run23_0 : piece library 23 L23 65536 2293764=true := by decide +kernel
theorem run23_1 : piece library 23 L23 2293764 3801088=true := by decide +kernel
theorem head24 : header library 24 L24=true := by decide +kernel
theorem run24_0 : piece library 24 L24 65536 1441796=true := by decide +kernel
theorem run24_1 : piece library 24 L24 1441796 3801088=true := by decide +kernel
theorem head25 : header library 25 L25=true := by decide +kernel
theorem run25_0 : piece library 25 L25 65536 983049=true := by decide +kernel
theorem run25_1 : piece library 25 L25 983049 2097167=true := by decide +kernel
theorem run25_2 : piece library 25 L25 2097167 3801088=true := by decide +kernel
theorem head26 : header library 26 L26=true := by decide +kernel
theorem run26_0 : piece library 26 L26 65536 720917=true := by decide +kernel
theorem run26_1 : piece library 26 L26 720917 1310733=true := by decide +kernel
end Eight29.Proof
