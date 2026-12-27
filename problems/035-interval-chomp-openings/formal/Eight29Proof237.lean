import Eight29Piece
import Eight29Library
import Eight29Sheet360
namespace Eight29.Proof
set_option maxHeartbeats 0
set_option maxRecDepth 100000
theorem head360 : header library 360 L360=true := by decide +kernel
theorem run360_0 : piece library 360 L360 65536 720905=true := by decide +kernel
theorem run360_1 : piece library 360 L360 720905 1310740=true := by decide +kernel
theorem run360_2 : piece library 360 L360 1310740 3014663=true := by decide +kernel
theorem run360_3 : piece library 360 L360 3014663 3801088=true := by decide +kernel
theorem head361 : header library 361 L361=true := by decide +kernel
theorem run361_0 : piece library 361 L361 65536 589834=true := by decide +kernel
theorem run361_1 : piece library 361 L361 589834 917513=true := by decide +kernel
theorem run361_2 : piece library 361 L361 917513 1310721=true := by decide +kernel
theorem run361_3 : piece library 361 L361 1310721 1769506=true := by decide +kernel
theorem run361_4 : piece library 361 L361 1769506 3801088=true := by decide +kernel
theorem head362 : header library 362 L362=true := by decide +kernel
theorem run362_0 : piece library 362 L362 65536 458849=true := by decide +kernel
theorem run362_1 : piece library 362 L362 458849 655407=true := by decide +kernel
theorem run362_2 : piece library 362 L362 655407 851999=true := by decide +kernel
theorem run362_3 : piece library 362 L362 851999 1048627=true := by decide +kernel
end Eight29.Proof
