import Eight29Piece
import Eight29Library
import Eight29Sheet084
namespace Eight29.Proof
set_option maxHeartbeats 0
set_option maxRecDepth 100000
theorem head84 : header library 84 L84=true := by decide +kernel
theorem run84_0 : piece library 84 L84 65536 458778=true := by decide +kernel
theorem run84_1 : piece library 84 L84 458778 524602=true := by decide +kernel
theorem run84_2 : piece library 84 L84 524602 590515=true := by decide +kernel
theorem run84_3 : piece library 84 L84 590515 655896=true := by decide +kernel
theorem run84_4 : piece library 84 L84 655896 721110=true := by decide +kernel
theorem run84_5 : piece library 84 L84 721110 786462=true := by decide +kernel
theorem run84_6 : piece library 84 L84 786462 786920=true := by decide +kernel
theorem run84_7 : piece library 84 L84 786920 788482=true := by decide +kernel
theorem run84_8 : piece library 84 L84 788482 852306=true := by decide +kernel
theorem run84_9 : piece library 84 L84 852306 853412=true := by decide +kernel
theorem run84_10 : piece library 84 L84 853412 917701=true := by decide +kernel
theorem run84_11 : piece library 84 L84 917701 918131=true := by decide +kernel
end Eight29.Proof
