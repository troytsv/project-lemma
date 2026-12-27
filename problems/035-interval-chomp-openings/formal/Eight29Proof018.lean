import Eight29Piece
import Eight29Library
import Eight29Sheet051
namespace Eight29.Proof
set_option maxHeartbeats 0
set_option maxRecDepth 100000
theorem run53_1 : piece library 53 L53 393326 524506=true := by decide +kernel
theorem run53_2 : piece library 53 L53 524506 983065=true := by decide +kernel
theorem run53_3 : piece library 53 L53 983065 2752524=true := by decide +kernel
theorem run53_4 : piece library 53 L53 2752524 3801088=true := by decide +kernel
theorem head54 : header library 54 L54=true := by decide +kernel
theorem run54_0 : piece library 54 L54 65536 393431=true := by decide +kernel
theorem run54_1 : piece library 54 L54 393431 589916=true := by decide +kernel
theorem run54_2 : piece library 54 L54 589916 1114125=true := by decide +kernel
theorem run54_3 : piece library 54 L54 1114125 1769476=true := by decide +kernel
theorem run54_4 : piece library 54 L54 1769476 3801088=true := by decide +kernel
theorem head55 : header library 55 L55=true := by decide +kernel
theorem run55_0 : piece library 55 L55 65536 458761=true := by decide +kernel
theorem run55_1 : piece library 55 L55 458761 655502=true := by decide +kernel
theorem run55_2 : piece library 55 L55 655502 983099=true := by decide +kernel
theorem run55_3 : piece library 55 L55 983099 1376269=true := by decide +kernel
end Eight29.Proof
