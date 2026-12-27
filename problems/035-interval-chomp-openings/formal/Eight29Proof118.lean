import Eight29Piece
import Eight29Library
import Eight29Sheet201
namespace Eight29.Proof
set_option maxHeartbeats 0
set_option maxRecDepth 100000
theorem run207_1 : piece library 207 L207 458875 655641=true := by decide +kernel
theorem run207_2 : piece library 207 L207 655641 917549=true := by decide +kernel
theorem run207_3 : piece library 207 L207 917549 1179691=true := by decide +kernel
theorem run207_4 : piece library 207 L207 1179691 1507355=true := by decide +kernel
theorem run207_5 : piece library 207 L207 1507355 2621460=true := by decide +kernel
theorem run207_6 : piece library 207 L207 2621460 3801088=true := by decide +kernel
theorem head208 : header library 208 L208=true := by decide +kernel
theorem run208_0 : piece library 208 L208 65536 589844=true := by decide +kernel
theorem run208_1 : piece library 208 L208 589844 721162=true := by decide +kernel
theorem run208_2 : piece library 208 L208 721162 917570=true := by decide +kernel
theorem run208_3 : piece library 208 L208 917570 1049024=true := by decide +kernel
theorem run208_4 : piece library 208 L208 1049024 1245310=true := by decide +kernel
theorem run208_5 : piece library 208 L208 1245310 1441822=true := by decide +kernel
theorem run208_6 : piece library 208 L208 1441822 1638412=true := by decide +kernel
end Eight29.Proof
