import Eight29Range000
import Eight29Range025
import Eight29Range050
import Eight29Range075
import Eight29Range100
import Eight29Range125
import Eight29Range150
import Eight29Range175
import Eight29Range200
import Eight29Range225
import Eight29Range250
import Eight29Range275
import Eight29Range300
import Eight29Range325
import Eight29Range350
import Eight29Range375
import Eight29Range400
namespace Eight29.Proof
set_option maxHeartbeats 0
set_option maxRecDepth 100000
theorem all : Region library 0 415 := (combine (combine (combine (combine range0 range25) (combine range50 range75)) (combine (combine range100 range125) (combine range150 range175))) (combine (combine (combine range200 range225) (combine range250 range275)) (combine (combine range300 range325) (combine range350 (combine range375 range400)))))
end Eight29.Proof
