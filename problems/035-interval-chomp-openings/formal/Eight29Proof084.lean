import Eight29Piece
import Eight29Library
import Eight29Sheet120
namespace Eight29.Proof
set_option maxHeartbeats 0
set_option maxRecDepth 100000
theorem run127_1 : piece library 127 L127 524457 655559=true := by decide +kernel
theorem run127_2 : piece library 127 L127 655559 852011=true := by decide +kernel
theorem run127_3 : piece library 127 L127 852011 1114165=true := by decide +kernel
theorem run127_4 : piece library 127 L127 1114165 3801088=true := by decide +kernel
theorem head128 : header library 128 L128=true := by decide +kernel
theorem run128_0 : piece library 128 L128 65536 458947=true := by decide +kernel
theorem run128_1 : piece library 128 L128 458947 590019=true := by decide +kernel
theorem run128_2 : piece library 128 L128 590019 786439=true := by decide +kernel
theorem run128_3 : piece library 128 L128 786439 983114=true := by decide +kernel
theorem run128_4 : piece library 128 L128 983114 3801088=true := by decide +kernel
theorem head129 : header library 129 L129=true := by decide +kernel
theorem run129_0 : piece library 129 L129 65536 524324=true := by decide +kernel
theorem run129_1 : piece library 129 L129 524324 655464=true := by decide +kernel
theorem run129_2 : piece library 129 L129 655464 851986=true := by decide +kernel
end Eight29.Proof
