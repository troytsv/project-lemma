import Eight29Piece
import Eight29Library
import Eight29Sheet084
namespace Eight29.Proof
set_option maxHeartbeats 0
set_option maxRecDepth 100000
theorem run85_28 : piece library 85 L85 1507353 1508627=true := by decide +kernel
theorem run85_29 : piece library 85 L85 1508627 1703970=true := by decide +kernel
theorem run85_30 : piece library 85 L85 1703970 3801088=true := by decide +kernel
end Eight29.Proof
