import Eight29Piece
import Eight29Library
import Eight29Sheet153
namespace Eight29.Proof
set_option maxHeartbeats 0
set_option maxRecDepth 100000
theorem head166 : header library 166 L166=true := by decide +kernel
theorem run166_0 : piece library 166 L166 65536 589911=true := by decide +kernel
theorem run166_1 : piece library 166 L166 589911 3801088=true := by decide +kernel
end Eight29.Proof
