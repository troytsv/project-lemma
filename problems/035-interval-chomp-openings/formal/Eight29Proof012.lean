import Eight29Piece
import Eight29Library
import Eight29Sheet040
namespace Eight29.Proof
set_option maxHeartbeats 0
set_option maxRecDepth 100000
theorem run42_1 : piece library 42 L42 852057 1048676=true := by decide +kernel
theorem run42_2 : piece library 42 L42 1048676 1245206=true := by decide +kernel
theorem run42_3 : piece library 42 L42 1245206 2359299=true := by decide +kernel
theorem run42_4 : piece library 42 L42 2359299 3801088=true := by decide +kernel
theorem head43 : header library 43 L43=true := by decide +kernel
theorem run43_0 : piece library 43 L43 65536 786560=true := by decide +kernel
theorem run43_1 : piece library 43 L43 786560 983115=true := by decide +kernel
theorem run43_2 : piece library 43 L43 983115 1114306=true := by decide +kernel
theorem run43_3 : piece library 43 L43 1114306 1769483=true := by decide +kernel
theorem run43_4 : piece library 43 L43 1769483 3801088=true := by decide +kernel
theorem head44 : header library 44 L44=true := by decide +kernel
theorem run44_0 : piece library 44 L44 65536 786436=true := by decide +kernel
theorem run44_1 : piece library 44 L44 786436 917559=true := by decide +kernel
theorem run44_2 : piece library 44 L44 917559 1048703=true := by decide +kernel
end Eight29.Proof
