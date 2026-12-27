import Eight29Piece
import Eight29Library
import Eight29Sheet061
namespace Eight29.Proof
set_option maxHeartbeats 0
set_option maxRecDepth 100000
theorem run65_1 : piece library 65 L65 393786 590154=true := by decide +kernel
theorem run65_2 : piece library 65 L65 590154 851994=true := by decide +kernel
theorem run65_3 : piece library 65 L65 851994 1114220=true := by decide +kernel
theorem run65_4 : piece library 65 L65 1114220 1376455=true := by decide +kernel
theorem run65_5 : piece library 65 L65 1376455 1507528=true := by decide +kernel
theorem run65_6 : piece library 65 L65 1507528 1573755=true := by decide +kernel
theorem run65_7 : piece library 65 L65 1573755 3801088=true := by decide +kernel
theorem head66 : header library 66 L66=true := by decide +kernel
theorem run66_0 : piece library 66 L66 65536 458759=true := by decide +kernel
theorem run66_1 : piece library 66 L66 458759 655565=true := by decide +kernel
theorem run66_2 : piece library 66 L66 655565 983076=true := by decide +kernel
theorem run66_3 : piece library 66 L66 983076 1310764=true := by decide +kernel
theorem run66_4 : piece library 66 L66 1310764 1441855=true := by decide +kernel
theorem run66_5 : piece library 66 L66 1441855 1507916=true := by decide +kernel
end Eight29.Proof
