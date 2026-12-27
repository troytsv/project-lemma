import Eight29Piece
import Eight29Library
import Eight29Sheet000
namespace Eight29.Proof
set_option maxHeartbeats 0
set_option maxRecDepth 100000
theorem head0 : header library 0 L0=true := by decide +kernel
theorem run0_0 : piece library 0 L0 65536 3735565=true := by decide +kernel
theorem run0_1 : piece library 0 L0 3735565 3801088=true := by decide +kernel
theorem head1 : header library 1 L1=true := by decide +kernel
theorem run1_0 : piece library 1 L1 65536 1572901=true := by decide +kernel
theorem run1_1 : piece library 1 L1 1572901 3473415=true := by decide +kernel
theorem run1_2 : piece library 1 L1 3473415 3801088=true := by decide +kernel
theorem head2 : header library 2 L2=true := by decide +kernel
theorem run2_0 : piece library 2 L2 65536 1441806=true := by decide +kernel
theorem run2_1 : piece library 2 L2 1441806 2555922=true := by decide +kernel
theorem run2_2 : piece library 2 L2 2555922 3670019=true := by decide +kernel
theorem run2_3 : piece library 2 L2 3670019 3801088=true := by decide +kernel
theorem head3 : header library 3 L3=true := by decide +kernel
theorem run3_0 : piece library 3 L3 65536 1376280=true := by decide +kernel
theorem run3_1 : piece library 3 L3 1376280 2293793=true := by decide +kernel
theorem run3_2 : piece library 3 L3 2293793 3407899=true := by decide +kernel
theorem run3_3 : piece library 3 L3 3407899 3801088=true := by decide +kernel
theorem head4 : header library 4 L4=true := by decide +kernel
theorem run4_0 : piece library 4 L4 65536 1310764=true := by decide +kernel
end Eight29.Proof
