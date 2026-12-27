import Eight29Piece
import Eight29Library
import Eight29Sheet279
namespace Eight29.Proof
set_option maxHeartbeats 0
set_option maxRecDepth 100000
theorem head279 : header library 279 L279=true := by decide +kernel
theorem run279_0 : piece library 279 L279 65536 458891=true := by decide +kernel
theorem run279_1 : piece library 279 L279 458891 590086=true := by decide +kernel
theorem run279_2 : piece library 279 L279 590086 721101=true := by decide +kernel
theorem run279_3 : piece library 279 L279 721101 852143=true := by decide +kernel
theorem run279_4 : piece library 279 L279 852143 1048611=true := by decide +kernel
theorem run279_5 : piece library 279 L279 1048611 1310893=true := by decide +kernel
theorem run279_6 : piece library 279 L279 1310893 3407880=true := by decide +kernel
theorem run279_7 : piece library 279 L279 3407880 3801088=true := by decide +kernel
theorem head280 : header library 280 L280=true := by decide +kernel
theorem run280_0 : piece library 280 L280 65536 524391=true := by decide +kernel
theorem run280_1 : piece library 280 L280 524391 721018=true := by decide +kernel
theorem run280_2 : piece library 280 L280 721018 917527=true := by decide +kernel
theorem run280_3 : piece library 280 L280 917527 1179679=true := by decide +kernel
theorem run280_4 : piece library 280 L280 1179679 3801088=true := by decide +kernel
end Eight29.Proof
