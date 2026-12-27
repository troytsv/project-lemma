import Eight29Piece
import Eight29Library
import Eight29Sheet040
namespace Eight29.Proof
set_option maxHeartbeats 0
set_option maxRecDepth 100000
theorem head49 : header library 49 L49=true := by decide +kernel
theorem run49_0 : piece library 49 L49 65536 458941=true := by decide +kernel
theorem run49_1 : piece library 49 L49 458941 589869=true := by decide +kernel
theorem run49_2 : piece library 49 L49 589869 655680=true := by decide +kernel
theorem run49_3 : piece library 49 L49 655680 786593=true := by decide +kernel
theorem run49_4 : piece library 49 L49 786593 1376260=true := by decide +kernel
theorem run49_5 : piece library 49 L49 1376260 3801088=true := by decide +kernel
theorem head50 : header library 50 L50=true := by decide +kernel
theorem run50_0 : piece library 50 L50 65536 393457=true := by decide +kernel
theorem run50_1 : piece library 50 L50 393457 524353=true := by decide +kernel
theorem run50_2 : piece library 50 L50 524353 590143=true := by decide +kernel
theorem run50_3 : piece library 50 L50 590143 721014=true := by decide +kernel
theorem run50_4 : piece library 50 L50 721014 1114130=true := by decide +kernel
theorem run50_5 : piece library 50 L50 1114130 3407892=true := by decide +kernel
end Eight29.Proof
