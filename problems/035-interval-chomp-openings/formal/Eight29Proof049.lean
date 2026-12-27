import Eight29Piece
import Eight29Library
import Eight29Sheet080
namespace Eight29.Proof
set_option maxHeartbeats 0
set_option maxRecDepth 100000
theorem head80 : header library 80 L80=true := by decide +kernel
theorem run80_0 : piece library 80 L80 65536 458903=true := by decide +kernel
theorem run80_1 : piece library 80 L80 458903 525044=true := by decide +kernel
theorem run80_2 : piece library 80 L80 525044 590515=true := by decide +kernel
theorem run80_3 : piece library 80 L80 590515 655664=true := by decide +kernel
theorem run80_4 : piece library 80 L80 655664 720916=true := by decide +kernel
theorem run80_5 : piece library 80 L80 720916 721398=true := by decide +kernel
theorem run80_6 : piece library 80 L80 721398 723086=true := by decide +kernel
theorem run80_7 : piece library 80 L80 723086 786803=true := by decide +kernel
theorem run80_8 : piece library 80 L80 786803 787663=true := by decide +kernel
theorem run80_9 : piece library 80 L80 787663 851986=true := by decide +kernel
theorem run80_10 : piece library 80 L80 851986 852416=true := by decide +kernel
theorem run80_11 : piece library 80 L80 852416 853586=true := by decide +kernel
end Eight29.Proof
