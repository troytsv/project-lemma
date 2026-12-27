import Eight29Piece
import Eight29Library
import Eight29Sheet360
namespace Eight29.Proof
set_option maxHeartbeats 0
set_option maxRecDepth 100000
theorem run364_3 : piece library 364 L364 786446 983106=true := by decide +kernel
theorem run364_4 : piece library 364 L364 983106 1245248=true := by decide +kernel
theorem run364_5 : piece library 364 L364 1245248 1703937=true := by decide +kernel
theorem run364_6 : piece library 364 L364 1703937 3211304=true := by decide +kernel
theorem run364_7 : piece library 364 L364 3211304 3801088=true := by decide +kernel
theorem head365 : header library 365 L365=true := by decide +kernel
theorem run365_0 : piece library 365 L365 65536 393560=true := by decide +kernel
theorem run365_1 : piece library 365 L365 393560 589831=true := by decide +kernel
theorem run365_2 : piece library 365 L365 589831 721282=true := by decide +kernel
theorem run365_3 : piece library 365 L365 721282 917934=true := by decide +kernel
theorem run365_4 : piece library 365 L365 917934 1179846=true := by decide +kernel
theorem run365_5 : piece library 365 L365 1179846 1572894=true := by decide +kernel
theorem run365_6 : piece library 365 L365 1572894 3801088=true := by decide +kernel
theorem head366 : header library 366 L366=true := by decide +kernel
theorem run366_0 : piece library 366 L366 65536 458757=true := by decide +kernel
end Eight29.Proof
