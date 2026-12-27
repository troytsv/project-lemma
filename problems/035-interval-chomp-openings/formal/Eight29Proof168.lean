import Eight29Piece
import Eight29Library
import Eight29Sheet235
namespace Eight29.Proof
set_option maxHeartbeats 0
set_option maxRecDepth 100000
theorem head235 : header library 235 L235=true := by decide +kernel
theorem run235_0 : piece library 235 L235 65536 458862=true := by decide +kernel
theorem run235_1 : piece library 235 L235 458862 589909=true := by decide +kernel
theorem run235_2 : piece library 235 L235 589909 655575=true := by decide +kernel
theorem run235_3 : piece library 235 L235 655575 721008=true := by decide +kernel
theorem run235_4 : piece library 235 L235 721008 786455=true := by decide +kernel
theorem run235_5 : piece library 235 L235 786455 786907=true := by decide +kernel
theorem run235_6 : piece library 235 L235 786907 851978=true := by decide +kernel
theorem run235_7 : piece library 235 L235 851978 852408=true := by decide +kernel
theorem run235_8 : piece library 235 L235 852408 854054=true := by decide +kernel
theorem run235_9 : piece library 235 L235 854054 917894=true := by decide +kernel
theorem run235_10 : piece library 235 L235 917894 918790=true := by decide +kernel
theorem run235_11 : piece library 235 L235 918790 983061=true := by decide +kernel
end Eight29.Proof
