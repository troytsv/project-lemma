import Eight29Piece
import Eight29Library
import Eight29Sheet302
namespace Eight29.Proof
set_option maxHeartbeats 0
set_option maxRecDepth 100000
theorem run304_1 : piece library 304 L304 655381 983241=true := by decide +kernel
theorem run304_2 : piece library 304 L304 983241 1179789=true := by decide +kernel
theorem run304_3 : piece library 304 L304 1179789 1310748=true := by decide +kernel
theorem run304_4 : piece library 304 L304 1310748 1376333=true := by decide +kernel
theorem run304_5 : piece library 304 L304 1376333 1507336=true := by decide +kernel
theorem run304_6 : piece library 304 L304 1507336 2555905=true := by decide +kernel
theorem run304_7 : piece library 304 L304 2555905 3801088=true := by decide +kernel
theorem head305 : header library 305 L305=true := by decide +kernel
theorem run305_0 : piece library 305 L305 65536 852072=true := by decide +kernel
theorem run305_1 : piece library 305 L305 852072 1179671=true := by decide +kernel
theorem run305_2 : piece library 305 L305 1179671 1245773=true := by decide +kernel
theorem run305_3 : piece library 305 L305 1245773 1376538=true := by decide +kernel
theorem run305_4 : piece library 305 L305 1376538 1507738=true := by decide +kernel
theorem run305_5 : piece library 305 L305 1507738 3801088=true := by decide +kernel
end Eight29.Proof
