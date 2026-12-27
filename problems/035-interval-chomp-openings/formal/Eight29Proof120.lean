import Eight29Piece
import Eight29Library
import Eight29Sheet210
namespace Eight29.Proof
set_option maxHeartbeats 0
set_option maxRecDepth 100000
theorem head210 : header library 210 L210=true := by decide +kernel
theorem run210_0 : piece library 210 L210 65536 524338=true := by decide +kernel
theorem run210_1 : piece library 210 L210 524338 655617=true := by decide +kernel
theorem run210_2 : piece library 210 L210 655617 851980=true := by decide +kernel
theorem run210_3 : piece library 210 L210 851980 983148=true := by decide +kernel
theorem run210_4 : piece library 210 L210 983148 1114596=true := by decide +kernel
theorem run210_5 : piece library 210 L210 1114596 1310847=true := by decide +kernel
theorem run210_6 : piece library 210 L210 1310847 1507390=true := by decide +kernel
theorem run210_7 : piece library 210 L210 1507390 1704011=true := by decide +kernel
theorem run210_8 : piece library 210 L210 1704011 3801088=true := by decide +kernel
theorem head211 : header library 211 L211=true := by decide +kernel
theorem run211_0 : piece library 211 L211 65536 458806=true := by decide +kernel
theorem run211_1 : piece library 211 L211 458806 655674=true := by decide +kernel
theorem run211_2 : piece library 211 L211 655674 983068=true := by decide +kernel
end Eight29.Proof
