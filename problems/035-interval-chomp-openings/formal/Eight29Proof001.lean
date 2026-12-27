import Eight29Piece
import Eight29Library
import Eight29Sheet000
namespace Eight29.Proof
set_option maxHeartbeats 0
set_option maxRecDepth 100000
theorem run4_1 : piece library 4 L4 1310764 2228252=true := by decide +kernel
theorem run4_2 : piece library 4 L4 2228252 3407877=true := by decide +kernel
theorem run4_3 : piece library 4 L4 3407877 3801088=true := by decide +kernel
theorem head5 : header library 5 L5=true := by decide +kernel
theorem run5_0 : piece library 5 L5 65536 1376282=true := by decide +kernel
theorem run5_1 : piece library 5 L5 1376282 2555942=true := by decide +kernel
theorem run5_2 : piece library 5 L5 2555942 3801088=true := by decide +kernel
theorem head6 : header library 6 L6=true := by decide +kernel
theorem run6_0 : piece library 6 L6 65536 1441796=true := by decide +kernel
theorem run6_1 : piece library 6 L6 1441796 2752551=true := by decide +kernel
theorem run6_2 : piece library 6 L6 2752551 3801088=true := by decide +kernel
theorem head7 : header library 7 L7=true := by decide +kernel
theorem run7_0 : piece library 7 L7 65536 1441803=true := by decide +kernel
theorem run7_1 : piece library 7 L7 1441803 3670025=true := by decide +kernel
theorem run7_2 : piece library 7 L7 3670025 3801088=true := by decide +kernel
theorem head8 : header library 8 L8=true := by decide +kernel
theorem run8_0 : piece library 8 L8 65536 1310750=true := by decide +kernel
end Eight29.Proof
