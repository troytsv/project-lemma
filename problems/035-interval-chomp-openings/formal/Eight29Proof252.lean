import Eight29Piece
import Eight29Library
import Eight29Sheet376
namespace Eight29.Proof
set_option maxHeartbeats 0
set_option maxRecDepth 100000
theorem run380_12 : piece library 380 L380 1115443 1245243=true := by decide +kernel
theorem run380_13 : piece library 380 L380 1245243 1376338=true := by decide +kernel
theorem run380_14 : piece library 380 L380 1376338 3801088=true := by decide +kernel
end Eight29.Proof
