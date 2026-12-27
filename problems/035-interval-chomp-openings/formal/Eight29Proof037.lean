import Eight29Piece
import Eight29Library
import Eight29Sheet072
namespace Eight29.Proof
set_option maxHeartbeats 0
set_option maxRecDepth 100000
theorem run75_16 : piece library 75 L75 1246416 1310989=true := by decide +kernel
theorem run75_17 : piece library 75 L75 1310989 1376477=true := by decide +kernel
theorem run75_18 : piece library 75 L75 1376477 1442121=true := by decide +kernel
theorem run75_19 : piece library 75 L75 1442121 1508398=true := by decide +kernel
theorem run75_20 : piece library 75 L75 1508398 3801088=true := by decide +kernel
end Eight29.Proof
