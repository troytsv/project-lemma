import Eight29Piece
import Eight29Library
import Eight29Sheet240
namespace Eight29.Proof
set_option maxHeartbeats 0
set_option maxRecDepth 100000
theorem run244_3 : piece library 244 L244 721264 852061=true := by decide +kernel
theorem run244_4 : piece library 244 L244 852061 917538=true := by decide +kernel
theorem run244_5 : piece library 244 L244 917538 983357=true := by decide +kernel
theorem run244_6 : piece library 244 L244 983357 1245221=true := by decide +kernel
theorem run244_7 : piece library 244 L244 1245221 1441962=true := by decide +kernel
theorem run244_8 : piece library 244 L244 1441962 3801088=true := by decide +kernel
theorem head245 : header library 245 L245=true := by decide +kernel
theorem run245_0 : piece library 245 L245 65536 1048614=true := by decide +kernel
theorem run245_1 : piece library 245 L245 1048614 3801088=true := by decide +kernel
theorem head246 : header library 246 L246=true := by decide +kernel
theorem run246_0 : piece library 246 L246 65536 589858=true := by decide +kernel
theorem run246_1 : piece library 246 L246 589858 721177=true := by decide +kernel
theorem run246_2 : piece library 246 L246 721177 1048611=true := by decide +kernel
theorem run246_3 : piece library 246 L246 1048611 3801088=true := by decide +kernel
end Eight29.Proof
