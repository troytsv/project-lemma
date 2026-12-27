import Eight29Piece
import Eight29Library
import Eight29Sheet061
namespace Eight29.Proof
set_option maxHeartbeats 0
set_option maxRecDepth 100000
theorem head61 : header library 61 L61=true := by decide +kernel
theorem run61_0 : piece library 61 L61 65536 458902=true := by decide +kernel
theorem run61_1 : piece library 61 L61 458902 655421=true := by decide +kernel
theorem run61_2 : piece library 61 L61 655421 852010=true := by decide +kernel
theorem run61_3 : piece library 61 L61 852010 1048635=true := by decide +kernel
theorem run61_4 : piece library 61 L61 1048635 1245470=true := by decide +kernel
theorem run61_5 : piece library 61 L61 1245470 1507383=true := by decide +kernel
theorem run61_6 : piece library 61 L61 1507383 1704048=true := by decide +kernel
theorem run61_7 : piece library 61 L61 1704048 3801088=true := by decide +kernel
theorem head62 : header library 62 L62=true := by decide +kernel
theorem run62_0 : piece library 62 L62 65536 458759=true := by decide +kernel
theorem run62_1 : piece library 62 L62 458759 655386=true := by decide +kernel
theorem run62_2 : piece library 62 L62 655386 852215=true := by decide +kernel
theorem run62_3 : piece library 62 L62 852215 1179682=true := by decide +kernel
end Eight29.Proof
