import Eight29Piece
import Eight29Library
import Eight29Sheet360
namespace Eight29.Proof
set_option maxHeartbeats 0
set_option maxRecDepth 100000
theorem run368_3 : piece library 368 L368 852254 1179844=true := by decide +kernel
theorem run368_4 : piece library 368 L368 1179844 1507407=true := by decide +kernel
theorem run368_5 : piece library 368 L368 1507407 3801088=true := by decide +kernel
end Eight29.Proof
