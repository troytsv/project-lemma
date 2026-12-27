import Eight29Piece
import Eight29Library
import Eight29Sheet184
namespace Eight29.Proof
set_option maxHeartbeats 0
set_option maxRecDepth 100000
theorem head184 : header library 184 L184=true := by decide +kernel
theorem run184_0 : piece library 184 L184 65536 720975=true := by decide +kernel
theorem run184_1 : piece library 184 L184 720975 1114256=true := by decide +kernel
theorem run184_2 : piece library 184 L184 1114256 1441856=true := by decide +kernel
theorem run184_3 : piece library 184 L184 1441856 1573011=true := by decide +kernel
theorem run184_4 : piece library 184 L184 1573011 1769545=true := by decide +kernel
theorem run184_5 : piece library 184 L184 1769545 2818079=true := by decide +kernel
theorem run184_6 : piece library 184 L184 2818079 3801088=true := by decide +kernel
theorem head185 : header library 185 L185=true := by decide +kernel
theorem run185_0 : piece library 185 L185 65536 852009=true := by decide +kernel
theorem run185_1 : piece library 185 L185 852009 1376320=true := by decide +kernel
theorem run185_2 : piece library 185 L185 1376320 1573018=true := by decide +kernel
theorem run185_3 : piece library 185 L185 1573018 2097157=true := by decide +kernel
theorem run185_4 : piece library 185 L185 2097157 3342343=true := by decide +kernel
end Eight29.Proof
