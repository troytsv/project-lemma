import Eight29Piece
import Eight29Library
import Eight29Sheet072
namespace Eight29.Proof
set_option maxHeartbeats 0
set_option maxRecDepth 100000
theorem head72 : header library 72 L72=true := by decide +kernel
theorem run72_0 : piece library 72 L72 65536 458895=true := by decide +kernel
theorem run72_1 : piece library 72 L72 458895 786537=true := by decide +kernel
theorem run72_2 : piece library 72 L72 786537 983133=true := by decide +kernel
theorem run72_3 : piece library 72 L72 983133 1048751=true := by decide +kernel
theorem run72_4 : piece library 72 L72 1048751 1114226=true := by decide +kernel
theorem run72_5 : piece library 72 L72 1114226 1115166=true := by decide +kernel
theorem run72_6 : piece library 72 L72 1115166 1180025=true := by decide +kernel
theorem run72_7 : piece library 72 L72 1180025 1245379=true := by decide +kernel
theorem run72_8 : piece library 72 L72 1245379 1310728=true := by decide +kernel
theorem run72_9 : piece library 72 L72 1310728 1311434=true := by decide +kernel
theorem run72_10 : piece library 72 L72 1311434 1441883=true := by decide +kernel
theorem run72_11 : piece library 72 L72 1441883 1638420=true := by decide +kernel
end Eight29.Proof
