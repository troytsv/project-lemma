import Eight29Piece
import Eight29Library
import Eight29Sheet086
namespace Eight29.Proof
set_option maxHeartbeats 0
set_option maxRecDepth 100000
theorem head86 : header library 86 L86=true := by decide +kernel
theorem run86_0 : piece library 86 L86 65536 524333=true := by decide +kernel
theorem run86_1 : piece library 86 L86 524333 655490=true := by decide +kernel
theorem run86_2 : piece library 86 L86 655490 721377=true := by decide +kernel
theorem run86_3 : piece library 86 L86 721377 852062=true := by decide +kernel
theorem run86_4 : piece library 86 L86 852062 917928=true := by decide +kernel
theorem run86_5 : piece library 86 L86 917928 1048785=true := by decide +kernel
theorem run86_6 : piece library 86 L86 1048785 1179678=true := by decide +kernel
theorem run86_7 : piece library 86 L86 1179678 1245271=true := by decide +kernel
theorem run86_8 : piece library 86 L86 1245271 1310891=true := by decide +kernel
theorem run86_9 : piece library 86 L86 1310891 1376456=true := by decide +kernel
theorem run86_10 : piece library 86 L86 1376456 1442292=true := by decide +kernel
theorem run86_11 : piece library 86 L86 1442292 3670023=true := by decide +kernel
end Eight29.Proof
