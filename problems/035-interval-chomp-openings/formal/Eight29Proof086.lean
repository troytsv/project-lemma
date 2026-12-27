import Eight29Piece
import Eight29Library
import Eight29Sheet120
namespace Eight29.Proof
set_option maxHeartbeats 0
set_option maxRecDepth 100000
theorem run132_2 : piece library 132 L132 524574 786515=true := by decide +kernel
theorem run132_3 : piece library 132 L132 786515 3801088=true := by decide +kernel
end Eight29.Proof
