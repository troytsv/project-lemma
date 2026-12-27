import Eight29Piece
import Eight29Library
import Eight29Sheet226
namespace Eight29.Proof
set_option maxHeartbeats 0
set_option maxRecDepth 100000
theorem run227_23 : piece library 227 L227 1245244 1245992=true := by decide +kernel
theorem run227_24 : piece library 227 L227 1245992 1311380=true := by decide +kernel
theorem run227_25 : piece library 227 L227 1311380 1441908=true := by decide +kernel
theorem run227_26 : piece library 227 L227 1441908 3801088=true := by decide +kernel
end Eight29.Proof
