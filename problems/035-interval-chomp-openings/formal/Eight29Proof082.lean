import Eight29Piece
import Eight29Library
import Eight29Sheet120
namespace Eight29.Proof
set_option maxHeartbeats 0
set_option maxRecDepth 100000
theorem run122_1 : piece library 122 L122 786488 983118=true := by decide +kernel
theorem run122_2 : piece library 122 L122 983118 1179752=true := by decide +kernel
theorem run122_3 : piece library 122 L122 1179752 1703983=true := by decide +kernel
theorem run122_4 : piece library 122 L122 1703983 3342367=true := by decide +kernel
theorem run122_5 : piece library 122 L122 3342367 3801088=true := by decide +kernel
theorem head123 : header library 123 L123=true := by decide +kernel
theorem run123_0 : piece library 123 L123 65536 786460=true := by decide +kernel
theorem run123_1 : piece library 123 L123 786460 917695=true := by decide +kernel
theorem run123_2 : piece library 123 L123 917695 1114345=true := by decide +kernel
theorem run123_3 : piece library 123 L123 1114345 1835017=true := by decide +kernel
theorem run123_4 : piece library 123 L123 1835017 3801088=true := by decide +kernel
theorem head124 : header library 124 L124=true := by decide +kernel
theorem run124_0 : piece library 124 L124 65536 720988=true := by decide +kernel
theorem run124_1 : piece library 124 L124 720988 852232=true := by decide +kernel
theorem run124_2 : piece library 124 L124 852232 1048803=true := by decide +kernel
end Eight29.Proof
