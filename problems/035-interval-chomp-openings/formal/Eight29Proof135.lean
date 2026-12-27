import Eight29Piece
import Eight29Library
import Eight29Sheet223
namespace Eight29.Proof
set_option maxHeartbeats 0
set_option maxRecDepth 100000
theorem head223 : header library 223 L223=true := by decide +kernel
theorem run223_0 : piece library 223 L223 65536 458984=true := by decide +kernel
theorem run223_1 : piece library 223 L223 458984 786524=true := by decide +kernel
theorem run223_2 : piece library 223 L223 786524 917579=true := by decide +kernel
theorem run223_3 : piece library 223 L223 917579 983129=true := by decide +kernel
theorem run223_4 : piece library 223 L223 983129 983993=true := by decide +kernel
theorem run223_5 : piece library 223 L223 983993 1048821=true := by decide +kernel
theorem run223_6 : piece library 223 L223 1048821 1049967=true := by decide +kernel
theorem run223_7 : piece library 223 L223 1049967 1114471=true := by decide +kernel
theorem run223_8 : piece library 223 L223 1114471 1115439=true := by decide +kernel
theorem run223_9 : piece library 223 L223 1115439 1179968=true := by decide +kernel
theorem run223_10 : piece library 223 L223 1179968 1180840=true := by decide +kernel
theorem run223_11 : piece library 223 L223 1180840 1245558=true := by decide +kernel
end Eight29.Proof
