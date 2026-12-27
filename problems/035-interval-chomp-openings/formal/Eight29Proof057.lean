import Eight29Piece
import Eight29Library
import Eight29Sheet082
namespace Eight29.Proof
set_option maxHeartbeats 0
set_option maxRecDepth 100000
theorem run82_25 : piece library 82 L82 1246502 1311110=true := by decide +kernel
theorem run82_26 : piece library 82 L82 1311110 1376350=true := by decide +kernel
theorem run82_27 : piece library 82 L82 1376350 1378006=true := by decide +kernel
theorem run82_28 : piece library 82 L82 1378006 1443243=true := by decide +kernel
theorem run82_29 : piece library 82 L82 1443243 1572885=true := by decide +kernel
theorem run82_30 : piece library 82 L82 1572885 2490375=true := by decide +kernel
theorem run82_31 : piece library 82 L82 2490375 3801088=true := by decide +kernel
theorem head83 : header library 83 L83=true := by decide +kernel
theorem run83_0 : piece library 83 L83 65536 458937=true := by decide +kernel
theorem run83_1 : piece library 83 L83 458937 590020=true := by decide +kernel
theorem run83_2 : piece library 83 L83 590020 655697=true := by decide +kernel
theorem run83_3 : piece library 83 L83 655697 721203=true := by decide +kernel
theorem run83_4 : piece library 83 L83 721203 786484=true := by decide +kernel
theorem run83_5 : piece library 83 L83 786484 787056=true := by decide +kernel
end Eight29.Proof
