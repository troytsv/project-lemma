import Eight29Piece
import Eight29Library
import Eight29Sheet210
namespace Eight29.Proof
set_option maxHeartbeats 0
set_option maxRecDepth 100000
theorem run212_10 : piece library 212 L212 1638527 1704111=true := by decide +kernel
theorem run212_11 : piece library 212 L212 1704111 3801088=true := by decide +kernel
theorem head213 : header library 213 L213=true := by decide +kernel
theorem run213_0 : piece library 213 L213 65536 393807=true := by decide +kernel
theorem run213_1 : piece library 213 L213 393807 655375=true := by decide +kernel
theorem run213_2 : piece library 213 L213 655375 852154=true := by decide +kernel
theorem run213_3 : piece library 213 L213 852154 1179679=true := by decide +kernel
theorem run213_4 : piece library 213 L213 1179679 1507358=true := by decide +kernel
theorem run213_5 : piece library 213 L213 1507358 1638457=true := by decide +kernel
theorem run213_6 : piece library 213 L213 1638457 3801088=true := by decide +kernel
theorem head214 : header library 214 L214=true := by decide +kernel
theorem run214_0 : piece library 214 L214 65536 524511=true := by decide +kernel
theorem run214_1 : piece library 214 L214 524511 720921=true := by decide +kernel
theorem run214_2 : piece library 214 L214 720921 852105=true := by decide +kernel
end Eight29.Proof
