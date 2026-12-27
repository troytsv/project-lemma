import Eight29Piece
import Eight29Library
import Eight29Sheet279
namespace Eight29.Proof
set_option maxHeartbeats 0
set_option maxRecDepth 100000
theorem run296_3 : piece library 296 L296 1048827 1310773=true := by decide +kernel
theorem run296_4 : piece library 296 L296 1310773 1572904=true := by decide +kernel
theorem run296_5 : piece library 296 L296 1572904 3801088=true := by decide +kernel
end Eight29.Proof
