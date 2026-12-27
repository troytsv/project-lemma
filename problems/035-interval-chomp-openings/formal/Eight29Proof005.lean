import Eight29Piece
import Eight29Library
import Eight29Sheet000
namespace Eight29.Proof
set_option maxHeartbeats 0
set_option maxRecDepth 100000
theorem run28_4 : piece library 28 L28 1376261 1835053=true := by decide +kernel
theorem run28_5 : piece library 28 L28 1835053 3801088=true := by decide +kernel
theorem head29 : header library 29 L29=true := by decide +kernel
theorem run29_0 : piece library 29 L29 65536 655398=true := by decide +kernel
theorem run29_1 : piece library 29 L29 655398 917539=true := by decide +kernel
theorem run29_2 : piece library 29 L29 917539 1114342=true := by decide +kernel
theorem run29_3 : piece library 29 L29 1114342 1376292=true := by decide +kernel
theorem run29_4 : piece library 29 L29 1376292 1638552=true := by decide +kernel
theorem run29_5 : piece library 29 L29 1638552 3801088=true := by decide +kernel
end Eight29.Proof
