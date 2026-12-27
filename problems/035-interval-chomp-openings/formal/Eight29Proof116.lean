import Eight29Piece
import Eight29Library
import Eight29Sheet201
namespace Eight29.Proof
set_option maxHeartbeats 0
set_option maxRecDepth 100000
theorem run202_3 : piece library 202 L202 590010 721064=true := by decide +kernel
theorem run202_4 : piece library 202 L202 721064 1507339=true := by decide +kernel
theorem run202_5 : piece library 202 L202 1507339 3801088=true := by decide +kernel
theorem head203 : header library 203 L203=true := by decide +kernel
theorem run203_0 : piece library 203 L203 65536 393268=true := by decide +kernel
theorem run203_1 : piece library 203 L203 393268 524384=true := by decide +kernel
theorem run203_2 : piece library 203 L203 524384 655487=true := by decide +kernel
theorem run203_3 : piece library 203 L203 655487 1376265=true := by decide +kernel
theorem run203_4 : piece library 203 L203 1376265 3538952=true := by decide +kernel
theorem run203_5 : piece library 203 L203 3538952 3801088=true := by decide +kernel
theorem head204 : header library 204 L204=true := by decide +kernel
theorem run204_0 : piece library 204 L204 65536 393378=true := by decide +kernel
theorem run204_1 : piece library 204 L204 393378 589958=true := by decide +kernel
theorem run204_2 : piece library 204 L204 589958 983086=true := by decide +kernel
theorem run204_3 : piece library 204 L204 983086 1638410=true := by decide +kernel
end Eight29.Proof
