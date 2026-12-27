import Eight29Piece
import Eight29Library
import Eight29Sheet082
namespace Eight29.Proof
set_option maxHeartbeats 0
set_option maxRecDepth 100000
theorem head82 : header library 82 L82=true := by decide +kernel
theorem run82_0 : piece library 82 L82 65536 458798=true := by decide +kernel
theorem run82_1 : piece library 82 L82 458798 524612=true := by decide +kernel
theorem run82_2 : piece library 82 L82 524612 590356=true := by decide +kernel
theorem run82_3 : piece library 82 L82 590356 655758=true := by decide +kernel
theorem run82_4 : piece library 82 L82 655758 721065=true := by decide +kernel
theorem run82_5 : piece library 82 L82 721065 722215=true := by decide +kernel
theorem run82_6 : piece library 82 L82 722215 786807=true := by decide +kernel
theorem run82_7 : piece library 82 L82 786807 788073=true := by decide +kernel
theorem run82_8 : piece library 82 L82 788073 852145=true := by decide +kernel
theorem run82_9 : piece library 82 L82 852145 852745=true := by decide +kernel
theorem run82_10 : piece library 82 L82 852745 917602=true := by decide +kernel
theorem run82_11 : piece library 82 L82 917602 918032=true := by decide +kernel
end Eight29.Proof
