import Eight29Piece
import Eight29Library
import Eight29Sheet223
namespace Eight29.Proof
set_option maxHeartbeats 0
set_option maxRecDepth 100000
theorem run225_21 : piece library 225 L225 1376340 1442048=true := by decide +kernel
theorem run225_22 : piece library 225 L225 1442048 3801088=true := by decide +kernel
end Eight29.Proof
