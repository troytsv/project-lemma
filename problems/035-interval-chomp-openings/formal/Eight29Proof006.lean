import Eight29Piece
import Eight29Library
import Eight29Sheet030
namespace Eight29.Proof
set_option maxHeartbeats 0
set_option maxRecDepth 100000
theorem head30 : header library 30 L30=true := by decide +kernel
theorem run30_0 : piece library 30 L30 65536 655532=true := by decide +kernel
theorem run30_1 : piece library 30 L30 655532 983114=true := by decide +kernel
theorem run30_2 : piece library 30 L30 983114 1245360=true := by decide +kernel
theorem run30_3 : piece library 30 L30 1245360 1572912=true := by decide +kernel
theorem run30_4 : piece library 30 L30 1572912 2752518=true := by decide +kernel
theorem run30_5 : piece library 30 L30 2752518 3801088=true := by decide +kernel
theorem head31 : header library 31 L31=true := by decide +kernel
theorem run31_0 : piece library 31 L31 65536 655378=true := by decide +kernel
theorem run31_1 : piece library 31 L31 655378 917543=true := by decide +kernel
theorem run31_2 : piece library 31 L31 917543 1179674=true := by decide +kernel
theorem run31_3 : piece library 31 L31 1179674 1441821=true := by decide +kernel
theorem run31_4 : piece library 31 L31 1441821 1638480=true := by decide +kernel
theorem run31_5 : piece library 31 L31 1638480 2686999=true := by decide +kernel
end Eight29.Proof
