import Eight29Piece
import Eight29Library
import Eight29Sheet051
namespace Eight29.Proof
set_option maxHeartbeats 0
set_option maxRecDepth 100000
theorem head51 : header library 51 L51=true := by decide +kernel
theorem run51_0 : piece library 51 L51 65536 393250=true := by decide +kernel
theorem run51_1 : piece library 51 L51 393250 458978=true := by decide +kernel
theorem run51_2 : piece library 51 L51 458978 589829=true := by decide +kernel
theorem run51_3 : piece library 51 L51 589829 655588=true := by decide +kernel
theorem run51_4 : piece library 51 L51 655588 1179672=true := by decide +kernel
theorem run51_5 : piece library 51 L51 1179672 3538963=true := by decide +kernel
theorem run51_6 : piece library 51 L51 3538963 3801088=true := by decide +kernel
theorem head52 : header library 52 L52=true := by decide +kernel
theorem run52_0 : piece library 52 L52 65536 393278=true := by decide +kernel
theorem run52_1 : piece library 52 L52 393278 524379=true := by decide +kernel
theorem run52_2 : piece library 52 L52 524379 655464=true := by decide +kernel
theorem run52_3 : piece library 52 L52 655464 1572876=true := by decide +kernel
theorem run52_4 : piece library 52 L52 1572876 3801088=true := by decide +kernel
theorem head53 : header library 53 L53=true := by decide +kernel
theorem run53_0 : piece library 53 L53 65536 393326=true := by decide +kernel
end Eight29.Proof
