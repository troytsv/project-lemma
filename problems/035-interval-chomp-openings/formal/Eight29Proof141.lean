import Eight29Piece
import Eight29Library
import Eight29Sheet226
namespace Eight29.Proof
set_option maxHeartbeats 0
set_option maxRecDepth 100000
theorem head226 : header library 226 L226=true := by decide +kernel
theorem run226_0 : piece library 226 L226 65536 524383=true := by decide +kernel
theorem run226_1 : piece library 226 L226 524383 656039=true := by decide +kernel
theorem run226_2 : piece library 226 L226 656039 786445=true := by decide +kernel
theorem run226_3 : piece library 226 L226 786445 786983=true := by decide +kernel
theorem run226_4 : piece library 226 L226 786983 852155=true := by decide +kernel
theorem run226_5 : piece library 226 L226 852155 852885=true := by decide +kernel
theorem run226_6 : piece library 226 L226 852885 917724=true := by decide +kernel
theorem run226_7 : piece library 226 L226 917724 918154=true := by decide +kernel
theorem run226_8 : piece library 226 L226 918154 983064=true := by decide +kernel
theorem run226_9 : piece library 226 L226 983064 983494=true := by decide +kernel
theorem run226_10 : piece library 226 L226 983494 984016=true := by decide +kernel
theorem run226_11 : piece library 226 L226 984016 986050=true := by decide +kernel
end Eight29.Proof
