import Eight29Piece
import Eight29Library
import Eight29Sheet080
namespace Eight29.Proof
set_option maxHeartbeats 0
set_option maxRecDepth 100000
theorem run81_28 : piece library 81 L81 1441846 1507983=true := by decide +kernel
theorem run81_29 : piece library 81 L81 1507983 3735557=true := by decide +kernel
theorem run81_30 : piece library 81 L81 3735557 3801088=true := by decide +kernel
end Eight29.Proof
