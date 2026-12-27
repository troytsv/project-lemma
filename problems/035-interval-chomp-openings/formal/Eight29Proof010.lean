import Eight29Piece
import Eight29Library
import Eight29Sheet030
namespace Eight29.Proof
set_option maxHeartbeats 0
set_option maxRecDepth 100000
theorem run38_4 : piece library 38 L38 2228230 3473462=true := by decide +kernel
theorem run38_5 : piece library 38 L38 3473462 3801088=true := by decide +kernel
theorem head39 : header library 39 L39=true := by decide +kernel
theorem run39_0 : piece library 39 L39 65536 917557=true := by decide +kernel
theorem run39_1 : piece library 39 L39 917557 1245202=true := by decide +kernel
theorem run39_2 : piece library 39 L39 1245202 1441864=true := by decide +kernel
theorem run39_3 : piece library 39 L39 1441864 2097155=true := by decide +kernel
theorem run39_4 : piece library 39 L39 2097155 3473443=true := by decide +kernel
theorem run39_5 : piece library 39 L39 3473443 3801088=true := by decide +kernel
end Eight29.Proof
