import Eight29Piece
import Eight29Library
import Eight29Sheet061
namespace Eight29.Proof
set_option maxHeartbeats 0
set_option maxRecDepth 100000
theorem run63_10 : piece library 63 L63 1444187 1508101=true := by decide +kernel
theorem run63_11 : piece library 63 L63 1508101 1573415=true := by decide +kernel
theorem run63_12 : piece library 63 L63 1573415 1769525=true := by decide +kernel
theorem run63_13 : piece library 63 L63 1769525 3801088=true := by decide +kernel
theorem head64 : header library 64 L64=true := by decide +kernel
theorem run64_0 : piece library 64 L64 65536 393727=true := by decide +kernel
theorem run64_1 : piece library 64 L64 393727 589899=true := by decide +kernel
theorem run64_2 : piece library 64 L64 589899 786474=true := by decide +kernel
theorem run64_3 : piece library 64 L64 786474 983206=true := by decide +kernel
theorem run64_4 : piece library 64 L64 983206 1245328=true := by decide +kernel
theorem run64_5 : piece library 64 L64 1245328 1441950=true := by decide +kernel
theorem run64_6 : piece library 64 L64 1441950 1703942=true := by decide +kernel
theorem run64_7 : piece library 64 L64 1703942 3801088=true := by decide +kernel
theorem head65 : header library 65 L65=true := by decide +kernel
theorem run65_0 : piece library 65 L65 65536 393786=true := by decide +kernel
end Eight29.Proof
