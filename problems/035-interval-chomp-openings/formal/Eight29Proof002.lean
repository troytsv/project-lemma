import Eight29Piece
import Eight29Library
import Eight29Sheet000
namespace Eight29.Proof
set_option maxHeartbeats 0
set_option maxRecDepth 100000
theorem run8_1 : piece library 8 L8 1310750 3473421=true := by decide +kernel
theorem run8_2 : piece library 8 L8 3473421 3801088=true := by decide +kernel
theorem head9 : header library 9 L9=true := by decide +kernel
theorem run9_0 : piece library 9 L9 65536 1441798=true := by decide +kernel
theorem run9_1 : piece library 9 L9 1441798 3670018=true := by decide +kernel
theorem run9_2 : piece library 9 L9 3670018 3801088=true := by decide +kernel
theorem head10 : header library 10 L10=true := by decide +kernel
theorem run10_0 : piece library 10 L10 65536 1376280=true := by decide +kernel
theorem run10_1 : piece library 10 L10 1376280 3538968=true := by decide +kernel
theorem run10_2 : piece library 10 L10 3538968 3801088=true := by decide +kernel
theorem head11 : header library 11 L11=true := by decide +kernel
theorem run11_0 : piece library 11 L11 65536 1638401=true := by decide +kernel
theorem run11_1 : piece library 11 L11 1638401 3801088=true := by decide +kernel
theorem head12 : header library 12 L12=true := by decide +kernel
theorem run12_0 : piece library 12 L12 65536 1703942=true := by decide +kernel
theorem run12_1 : piece library 12 L12 1703942 3801088=true := by decide +kernel
theorem head13 : header library 13 L13=true := by decide +kernel
theorem run13_0 : piece library 13 L13 65536 2293763=true := by decide +kernel
theorem run13_1 : piece library 13 L13 2293763 3801088=true := by decide +kernel
end Eight29.Proof
