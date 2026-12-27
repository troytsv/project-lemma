import Eight29Piece
import Eight29Library
import Eight29Sheet231
namespace Eight29.Proof
set_option maxHeartbeats 0
set_option maxRecDepth 100000
theorem head231 : header library 231 L231=true := by decide +kernel
theorem run231_0 : piece library 231 L231 65536 458803=true := by decide +kernel
theorem run231_1 : piece library 231 L231 458803 524591=true := by decide +kernel
theorem run231_2 : piece library 231 L231 524591 590270=true := by decide +kernel
theorem run231_3 : piece library 231 L231 590270 655765=true := by decide +kernel
theorem run231_4 : piece library 231 L231 655765 721112=true := by decide +kernel
theorem run231_5 : piece library 231 L231 721112 786459=true := by decide +kernel
theorem run231_6 : piece library 231 L231 786459 786962=true := by decide +kernel
theorem run231_7 : piece library 231 L231 786962 851997=true := by decide +kernel
theorem run231_8 : piece library 231 L231 851997 852470=true := by decide +kernel
theorem run231_9 : piece library 231 L231 852470 854088=true := by decide +kernel
theorem run231_10 : piece library 231 L231 854088 917925=true := by decide +kernel
theorem run231_11 : piece library 231 L231 917925 918879=true := by decide +kernel
end Eight29.Proof
