import Eight29Piece
import Eight29Library
import Eight29Sheet201
namespace Eight29.Proof
set_option maxHeartbeats 0
set_option maxRecDepth 100000
theorem head201 : header library 201 L201=true := by decide +kernel
theorem run201_0 : piece library 201 L201 65536 393244=true := by decide +kernel
theorem run201_1 : piece library 201 L201 393244 458866=true := by decide +kernel
theorem run201_2 : piece library 201 L201 458866 524289=true := by decide +kernel
theorem run201_3 : piece library 201 L201 524289 525029=true := by decide +kernel
theorem run201_4 : piece library 201 L201 525029 655364=true := by decide +kernel
theorem run201_5 : piece library 201 L201 655364 720952=true := by decide +kernel
theorem run201_6 : piece library 201 L201 720952 852050=true := by decide +kernel
theorem run201_7 : piece library 201 L201 852050 1769494=true := by decide +kernel
theorem run201_8 : piece library 201 L201 1769494 3801088=true := by decide +kernel
theorem head202 : header library 202 L202=true := by decide +kernel
theorem run202_0 : piece library 202 L202 65536 393252=true := by decide +kernel
theorem run202_1 : piece library 202 L202 393252 459057=true := by decide +kernel
theorem run202_2 : piece library 202 L202 459057 590010=true := by decide +kernel
end Eight29.Proof
