import Eight29Piece
import Eight29Library
import Eight29Sheet215
namespace Eight29.Proof
set_option maxHeartbeats 0
set_option maxRecDepth 100000
theorem head215 : header library 215 L215=true := by decide +kernel
theorem run215_0 : piece library 215 L215 65536 393776=true := by decide +kernel
theorem run215_1 : piece library 215 L215 393776 590012=true := by decide +kernel
theorem run215_2 : piece library 215 L215 590012 786658=true := by decide +kernel
theorem run215_3 : piece library 215 L215 786658 1048654=true := by decide +kernel
theorem run215_4 : piece library 215 L215 1048654 1310760=true := by decide +kernel
theorem run215_5 : piece library 215 L215 1310760 1376636=true := by decide +kernel
theorem run215_6 : piece library 215 L215 1376636 1507340=true := by decide +kernel
theorem run215_7 : piece library 215 L215 1507340 1638526=true := by decide +kernel
theorem run215_8 : piece library 215 L215 1638526 3801088=true := by decide +kernel
theorem head216 : header library 216 L216=true := by decide +kernel
theorem run216_0 : piece library 216 L216 65536 393831=true := by decide +kernel
theorem run216_1 : piece library 216 L216 393831 655366=true := by decide +kernel
theorem run216_2 : piece library 216 L216 655366 852185=true := by decide +kernel
end Eight29.Proof
