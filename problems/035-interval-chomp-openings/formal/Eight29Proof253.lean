import Eight29Piece
import Eight29Library
import Eight29Sheet381
namespace Eight29.Proof
set_option maxHeartbeats 0
set_option maxRecDepth 100000
theorem head381 : header library 381 L381=true := by decide +kernel
theorem run381_0 : piece library 381 L381 65536 524334=true := by decide +kernel
theorem run381_1 : piece library 381 L381 524334 655414=true := by decide +kernel
theorem run381_2 : piece library 381 L381 655414 656654=true := by decide +kernel
theorem run381_3 : piece library 381 L381 656654 721424=true := by decide +kernel
theorem run381_4 : piece library 381 L381 721424 786505=true := by decide +kernel
theorem run381_5 : piece library 381 L381 786505 787429=true := by decide +kernel
theorem run381_6 : piece library 381 L381 787429 852379=true := by decide +kernel
theorem run381_7 : piece library 381 L381 852379 853889=true := by decide +kernel
theorem run381_8 : piece library 381 L381 853889 917911=true := by decide +kernel
theorem run381_9 : piece library 381 L381 917911 919189=true := by decide +kernel
theorem run381_10 : piece library 381 L381 919189 983275=true := by decide +kernel
theorem run381_11 : piece library 381 L381 983275 983897=true := by decide +kernel
end Eight29.Proof
