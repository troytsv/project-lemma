import Eight29Piece
import Eight29Library
import Eight29Sheet220
namespace Eight29.Proof
set_option maxHeartbeats 0
set_option maxRecDepth 100000
theorem run220_12 : piece library 220 L220 1442361 1507535=true := by decide +kernel
theorem run220_13 : piece library 220 L220 1507535 1509271=true := by decide +kernel
theorem run220_14 : piece library 220 L220 1509271 1703974=true := by decide +kernel
theorem run220_15 : piece library 220 L220 1703974 3801088=true := by decide +kernel
theorem head221 : header library 221 L221=true := by decide +kernel
theorem run221_0 : piece library 221 L221 65536 458846=true := by decide +kernel
theorem run221_1 : piece library 221 L221 458846 786439=true := by decide +kernel
theorem run221_2 : piece library 221 L221 786439 983168=true := by decide +kernel
theorem run221_3 : piece library 221 L221 983168 1049041=true := by decide +kernel
theorem run221_4 : piece library 221 L221 1049041 1114414=true := by decide +kernel
theorem run221_5 : piece library 221 L221 1114414 1179751=true := by decide +kernel
theorem run221_6 : piece library 221 L221 1179751 1180557=true := by decide +kernel
theorem run221_7 : piece library 221 L221 1180557 1245508=true := by decide +kernel
theorem run221_8 : piece library 221 L221 1245508 1310725=true := by decide +kernel
end Eight29.Proof
