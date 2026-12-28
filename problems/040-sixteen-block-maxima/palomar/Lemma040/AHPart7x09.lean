module

public import Lemma040.AHBook7
public import Lemma040.AHBook8

@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 12288
set_option maxHeartbeats 12000000

namespace Cov.HighSuffix.All

def a7p673 : List Ticket := [.price 673 0x7c005e0018000c000c0064000f000f000f000f004600460046004600000000003c00c2,
  .price 674 0x7c005e0018000c000c0064000f000f000f000f004600460046004600000000003c00c2,
  .price 675 0x4b0029001e000f000f0029000f000f000f000f0029000b000f001e0000000f00210065]
def hints7p673 : List Hint := [⟨[17456,32812,33984,34560,59392,61440,17428],[0,0,70,70,70,70,15,15,15,15,100,12,12,24,94,124]⟩,
  ⟨[17456,32812,33984,34560,59392,61440,32796],[0,0,70,70,70,70,15,15,15,15,100,12,12,24,94,124]⟩,
  ⟨[17456,32812,33984,34560,59392,61440,32805],[15,0,30,15,11,41,15,15,15,15,41,15,15,30,41,75]⟩]
theorem pass7p673 : scan 7 t7p673 (some t8) t7p673.rows a7p673 = true :=
  verify (hints := hints7p673) (by decide +kernel)

end Cov.HighSuffix.All
