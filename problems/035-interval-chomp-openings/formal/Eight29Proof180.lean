import Eight29Piece
import Eight29Library
import Eight29Sheet240
namespace Eight29.Proof
set_option maxHeartbeats 0
set_option maxRecDepth 100000
theorem run240_12 : piece library 240 L240 1180581 1310733=true := by decide +kernel
theorem run240_13 : piece library 240 L240 1310733 1376655=true := by decide +kernel
theorem run240_14 : piece library 240 L240 1376655 1573197=true := by decide +kernel
theorem run240_15 : piece library 240 L240 1573197 3801088=true := by decide +kernel
theorem head241 : header library 241 L241=true := by decide +kernel
theorem run241_0 : piece library 241 L241 65536 458832=true := by decide +kernel
theorem run241_1 : piece library 241 L241 458832 589920=true := by decide +kernel
theorem run241_2 : piece library 241 L241 589920 720902=true := by decide +kernel
theorem run241_3 : piece library 241 L241 720902 786659=true := by decide +kernel
theorem run241_4 : piece library 241 L241 786659 852347=true := by decide +kernel
theorem run241_5 : piece library 241 L241 852347 918017=true := by decide +kernel
theorem run241_6 : piece library 241 L241 918017 983461=true := by decide +kernel
theorem run241_7 : piece library 241 L241 983461 1048871=true := by decide +kernel
theorem run241_8 : piece library 241 L241 1048871 1049717=true := by decide +kernel
end Eight29.Proof
