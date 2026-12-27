import Eight29Piece
import Eight29Library
import Eight29Sheet384
namespace Eight29.Proof
set_option maxHeartbeats 0
set_option maxRecDepth 100000
theorem head384 : header library 384 L384=true := by decide +kernel
theorem run384_0 : piece library 384 L384 65536 458905=true := by decide +kernel
theorem run384_1 : piece library 384 L384 458905 589863=true := by decide +kernel
theorem run384_2 : piece library 384 L384 589863 655645=true := by decide +kernel
theorem run384_3 : piece library 384 L384 655645 721198=true := by decide +kernel
theorem run384_4 : piece library 384 L384 721198 786606=true := by decide +kernel
theorem run384_5 : piece library 384 L384 786606 787910=true := by decide +kernel
theorem run384_6 : piece library 384 L384 787910 852508=true := by decide +kernel
theorem run384_7 : piece library 384 L384 852508 917695=true := by decide +kernel
theorem run384_8 : piece library 384 L384 917695 983110=true := by decide +kernel
theorem run384_9 : piece library 384 L384 983110 1048624=true := by decide +kernel
theorem run384_10 : piece library 384 L384 1048624 1114180=true := by decide +kernel
theorem run384_11 : piece library 384 L384 1114180 1179871=true := by decide +kernel
end Eight29.Proof
