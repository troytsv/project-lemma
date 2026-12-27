import Eight29Piece
import Eight29Library
import Eight29Sheet220
namespace Eight29.Proof
set_option maxHeartbeats 0
set_option maxRecDepth 100000
theorem head220 : header library 220 L220=true := by decide +kernel
theorem run220_0 : piece library 220 L220 65536 458817=true := by decide +kernel
theorem run220_1 : piece library 220 L220 458817 721035=true := by decide +kernel
theorem run220_2 : piece library 220 L220 721035 1048598=true := by decide +kernel
theorem run220_3 : piece library 220 L220 1048598 1114289=true := by decide +kernel
theorem run220_4 : piece library 220 L220 1114289 1179858=true := by decide +kernel
theorem run220_5 : piece library 220 L220 1179858 1245190=true := by decide +kernel
theorem run220_6 : piece library 220 L220 1245190 1245790=true := by decide +kernel
theorem run220_7 : piece library 220 L220 1245790 1310929=true := by decide +kernel
theorem run220_8 : piece library 220 L220 1310929 1311881=true := by decide +kernel
theorem run220_9 : piece library 220 L220 1311881 1376544=true := by decide +kernel
theorem run220_10 : piece library 220 L220 1376544 1378032=true := by decide +kernel
theorem run220_11 : piece library 220 L220 1378032 1442361=true := by decide +kernel
end Eight29.Proof
