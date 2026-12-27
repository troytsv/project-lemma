import Eight29Piece
import Eight29Library
import Eight29Sheet302
namespace Eight29.Proof
set_option maxHeartbeats 0
set_option maxRecDepth 100000
theorem head308 : header library 308 L308=true := by decide +kernel
theorem run308_0 : piece library 308 L308 65536 851989=true := by decide +kernel
theorem run308_1 : piece library 308 L308 851989 1048674=true := by decide +kernel
theorem run308_2 : piece library 308 L308 1048674 1179696=true := by decide +kernel
theorem run308_3 : piece library 308 L308 1179696 1245548=true := by decide +kernel
theorem run308_4 : piece library 308 L308 1245548 1376340=true := by decide +kernel
theorem run308_5 : piece library 308 L308 1376340 1442127=true := by decide +kernel
theorem run308_6 : piece library 308 L308 1442127 1703958=true := by decide +kernel
theorem run308_7 : piece library 308 L308 1703958 3801088=true := by decide +kernel
end Eight29.Proof
