import Eight29Piece
import Eight29Library
import Eight29Sheet133
namespace Eight29.Proof
set_option maxHeartbeats 0
set_option maxRecDepth 100000
theorem run145_1 : piece library 145 L145 655395 917537=true := by decide +kernel
theorem run145_2 : piece library 145 L145 917537 1179679=true := by decide +kernel
theorem run145_3 : piece library 145 L145 1179679 1441801=true := by decide +kernel
theorem run145_4 : piece library 145 L145 1441801 1573149=true := by decide +kernel
theorem run145_5 : piece library 145 L145 1573149 3801088=true := by decide +kernel
theorem head146 : header library 146 L146=true := by decide +kernel
theorem run146_0 : piece library 146 L146 65536 786449=true := by decide +kernel
theorem run146_1 : piece library 146 L146 786449 1179699=true := by decide +kernel
theorem run146_2 : piece library 146 L146 1179699 1507376=true := by decide +kernel
theorem run146_3 : piece library 146 L146 1507376 1769496=true := by decide +kernel
theorem run146_4 : piece library 146 L146 1769496 3801088=true := by decide +kernel
theorem head147 : header library 147 L147=true := by decide +kernel
theorem run147_0 : piece library 147 L147 65536 983072=true := by decide +kernel
theorem run147_1 : piece library 147 L147 983072 1507349=true := by decide +kernel
theorem run147_2 : piece library 147 L147 1507349 3801088=true := by decide +kernel
end Eight29.Proof
