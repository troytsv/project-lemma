import Eight29Piece
import Eight29Library
import Eight29Sheet302
namespace Eight29.Proof
set_option maxHeartbeats 0
set_option maxRecDepth 100000
theorem head302 : header library 302 L302=true := by decide +kernel
theorem run302_0 : piece library 302 L302 65536 524302=true := by decide +kernel
theorem run302_1 : piece library 302 L302 524302 655636=true := by decide +kernel
theorem run302_2 : piece library 302 L302 655636 852081=true := by decide +kernel
theorem run302_3 : piece library 302 L302 852081 1048650=true := by decide +kernel
theorem run302_4 : piece library 302 L302 1048650 1179653=true := by decide +kernel
theorem run302_5 : piece library 302 L302 1179653 1245303=true := by decide +kernel
theorem run302_6 : piece library 302 L302 1245303 1310889=true := by decide +kernel
theorem run302_7 : piece library 302 L302 1310889 1376342=true := by decide +kernel
theorem run302_8 : piece library 302 L302 1376342 1377334=true := by decide +kernel
theorem run302_9 : piece library 302 L302 1377334 1507338=true := by decide +kernel
theorem run302_10 : piece library 302 L302 1507338 1573166=true := by decide +kernel
theorem run302_11 : piece library 302 L302 1573166 3801088=true := by decide +kernel
end Eight29.Proof
