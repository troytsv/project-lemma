import Eight29Piece
import Eight29Library
import Eight29Sheet080
namespace Eight29.Proof
set_option maxHeartbeats 0
set_option maxRecDepth 100000
theorem run80_25 : piece library 80 L80 1114269 1114701=true := by decide +kernel
theorem run80_26 : piece library 80 L80 1114701 1116457=true := by decide +kernel
theorem run80_27 : piece library 80 L80 1116457 1179654=true := by decide +kernel
theorem run80_28 : piece library 80 L80 1179654 1180152=true := by decide +kernel
theorem run80_29 : piece library 80 L80 1180152 1182128=true := by decide +kernel
theorem run80_30 : piece library 80 L80 1182128 1245561=true := by decide +kernel
theorem run80_31 : piece library 80 L80 1245561 1310862=true := by decide +kernel
theorem run80_32 : piece library 80 L80 1310862 1376405=true := by decide +kernel
theorem run80_33 : piece library 80 L80 1376405 1507338=true := by decide +kernel
theorem run80_34 : piece library 80 L80 1507338 1703944=true := by decide +kernel
theorem run80_35 : piece library 80 L80 1703944 3801088=true := by decide +kernel
theorem head81 : header library 81 L81=true := by decide +kernel
theorem run81_0 : piece library 81 L81 65536 458929=true := by decide +kernel
theorem run81_1 : piece library 81 L81 458929 589877=true := by decide +kernel
end Eight29.Proof
