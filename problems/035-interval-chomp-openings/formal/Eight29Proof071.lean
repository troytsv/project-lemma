import Eight29Piece
import Eight29Library
import Eight29Sheet089
namespace Eight29.Proof
set_option maxHeartbeats 0
set_option maxRecDepth 100000
theorem head89 : header library 89 L89=true := by decide +kernel
theorem run89_0 : piece library 89 L89 65536 524398=true := by decide +kernel
theorem run89_1 : piece library 89 L89 524398 655586=true := by decide +kernel
theorem run89_2 : piece library 89 L89 655586 786538=true := by decide +kernel
theorem run89_3 : piece library 89 L89 786538 852316=true := by decide +kernel
theorem run89_4 : piece library 89 L89 852316 983085=true := by decide +kernel
theorem run89_5 : piece library 89 L89 983085 983815=true := by decide +kernel
theorem run89_6 : piece library 89 L89 983815 1049003=true := by decide +kernel
theorem run89_7 : piece library 89 L89 1049003 1114473=true := by decide +kernel
theorem run89_8 : piece library 89 L89 1114473 1179756=true := by decide +kernel
theorem run89_9 : piece library 89 L89 1179756 1180246=true := by decide +kernel
theorem run89_10 : piece library 89 L89 1180246 1245539=true := by decide +kernel
theorem run89_11 : piece library 89 L89 1245539 1310924=true := by decide +kernel
end Eight29.Proof
