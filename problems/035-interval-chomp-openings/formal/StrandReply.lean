import StrandField

namespace Interval.Strand.Reply
def drops : Nat → Nat
| 0 => 50161
| 1 => 50018
| 2 => 49732
| 3 => 37768
| 4 => 33680
| 5 => 33568
| 6 => 33344
| 7 => 128
| 8 => 256
| 9 => 512
| 10 => 5248
| 11 => 6144
| 12 => 4096
| 13 => 57344
| 14 => 49152
| _ => 32768

def safe : List Nat :=
  [0,6,9,15,27,29,1028,1041,1047,1067,1087,1143,1471,2065,2091,3072,3081,3087,3099,3101,3123,7193,7215,7323,7325,8194,8215,8235,8311,9231,10255,10351,11307,24631,24663,24703,25647,26671,31759,31855,57727,57983]

set_option maxHeartbeats 3000000 in
theorem cert : safe.all (chart 16 drops alert safe) := by decide +kernel

#print axioms cert
end Interval.Strand.Reply
