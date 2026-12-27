import Eight29Piece
import Eight29Library
import Eight29Sheet240
namespace Eight29.Proof
set_option maxHeartbeats 0
set_option maxRecDepth 100000
theorem head240 : header library 240 L240=true := by decide +kernel
theorem run240_0 : piece library 240 L240 65536 524327=true := by decide +kernel
theorem run240_1 : piece library 240 L240 524327 655420=true := by decide +kernel
theorem run240_2 : piece library 240 L240 655420 721198=true := by decide +kernel
theorem run240_3 : piece library 240 L240 721198 786930=true := by decide +kernel
theorem run240_4 : piece library 240 L240 786930 852716=true := by decide +kernel
theorem run240_5 : piece library 240 L240 852716 918124=true := by decide +kernel
theorem run240_6 : piece library 240 L240 918124 983448=true := by decide +kernel
theorem run240_7 : piece library 240 L240 983448 1048811=true := by decide +kernel
theorem run240_8 : piece library 240 L240 1048811 1114239=true := by decide +kernel
theorem run240_9 : piece library 240 L240 1114239 1114669=true := by decide +kernel
theorem run240_10 : piece library 240 L240 1114669 1179681=true := by decide +kernel
theorem run240_11 : piece library 240 L240 1179681 1180581=true := by decide +kernel
end Eight29.Proof
