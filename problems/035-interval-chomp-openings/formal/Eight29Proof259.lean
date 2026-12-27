import Eight29Piece
import Eight29Library
import Eight29Sheet384
namespace Eight29.Proof
set_option maxHeartbeats 0
set_option maxRecDepth 100000
theorem run384_12 : piece library 384 L384 1179871 1310971=true := by decide +kernel
theorem run384_13 : piece library 384 L384 1310971 1507509=true := by decide +kernel
theorem run384_14 : piece library 384 L384 1507509 3801088=true := by decide +kernel
theorem head385 : header library 385 L385=true := by decide +kernel
theorem run385_0 : piece library 385 L385 65536 458892=true := by decide +kernel
theorem run385_1 : piece library 385 L385 458892 590089=true := by decide +kernel
theorem run385_2 : piece library 385 L385 590089 720942=true := by decide +kernel
theorem run385_3 : piece library 385 L385 720942 786506=true := by decide +kernel
theorem run385_4 : piece library 385 L385 786506 852031=true := by decide +kernel
theorem run385_5 : piece library 385 L385 852031 917608=true := by decide +kernel
theorem run385_6 : piece library 385 L385 917608 983229=true := by decide +kernel
theorem run385_7 : piece library 385 L385 983229 1114149=true := by decide +kernel
theorem run385_8 : piece library 385 L385 1114149 1245224=true := by decide +kernel
theorem run385_9 : piece library 385 L385 1245224 1441841=true := by decide +kernel
end Eight29.Proof
