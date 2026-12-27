import Eight29Piece
import Eight29Library
import Eight29Sheet030
namespace Eight29.Proof
set_option maxHeartbeats 0
set_option maxRecDepth 100000
theorem run36_2 : piece library 36 L36 1376361 1703945=true := by decide +kernel
theorem run36_3 : piece library 36 L36 1703945 2818058=true := by decide +kernel
theorem run36_4 : piece library 36 L36 2818058 3801088=true := by decide +kernel
theorem head37 : header library 37 L37=true := by decide +kernel
theorem run37_0 : piece library 37 L37 65536 917520=true := by decide +kernel
theorem run37_1 : piece library 37 L37 917520 1310820=true := by decide +kernel
theorem run37_2 : piece library 37 L37 1310820 1572915=true := by decide +kernel
theorem run37_3 : piece library 37 L37 1572915 2162701=true := by decide +kernel
theorem run37_4 : piece library 37 L37 2162701 3473441=true := by decide +kernel
theorem run37_5 : piece library 37 L37 3473441 3801088=true := by decide +kernel
theorem head38 : header library 38 L38=true := by decide +kernel
theorem run38_0 : piece library 38 L38 65536 983041=true := by decide +kernel
theorem run38_1 : piece library 38 L38 983041 1310731=true := by decide +kernel
theorem run38_2 : piece library 38 L38 1310731 1507512=true := by decide +kernel
theorem run38_3 : piece library 38 L38 1507512 2228230=true := by decide +kernel
end Eight29.Proof
