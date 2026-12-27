import Eight29Piece
import Eight29Library
import Eight29Sheet193
namespace Eight29.Proof
set_option maxHeartbeats 0
set_option maxRecDepth 100000
theorem head193 : header library 193 L193=true := by decide +kernel
theorem run193_0 : piece library 193 L193 65536 851998=true := by decide +kernel
theorem run193_1 : piece library 193 L193 851998 983131=true := by decide +kernel
theorem run193_2 : piece library 193 L193 983131 1048844=true := by decide +kernel
theorem run193_3 : piece library 193 L193 1048844 1179785=true := by decide +kernel
theorem run193_4 : piece library 193 L193 1179785 1441812=true := by decide +kernel
theorem run193_5 : piece library 193 L193 1441812 3670017=true := by decide +kernel
theorem run193_6 : piece library 193 L193 3670017 3801088=true := by decide +kernel
theorem head194 : header library 194 L194=true := by decide +kernel
theorem run194_0 : piece library 194 L194 65536 786495=true := by decide +kernel
theorem run194_1 : piece library 194 L194 786495 917581=true := by decide +kernel
theorem run194_2 : piece library 194 L194 917581 983251=true := by decide +kernel
theorem run194_3 : piece library 194 L194 983251 1114142=true := by decide +kernel
theorem run194_4 : piece library 194 L194 1114142 1245247=true := by decide +kernel
theorem run194_5 : piece library 194 L194 1245247 2883592=true := by decide +kernel
end Eight29.Proof
