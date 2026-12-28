module

public import Lemma040.APBand
public import Lemma040.PJBookSmall
public import Lemma040.PJBookSix

@[expose] public section

set_option maxRecDepth 8192
set_option maxHeartbeats 7000000

namespace Cov.PreJoin.All
open Book

def a2x0 : List Nat := [61440]
def c2x0 : List Nat := []
def v2x0 : List Nat := [0xedcf876543210ba91007,
    0x1dcfe9876543210ba3003,
    0x2cfeda9876543210b7001]
theorem s2x0 : Selected t1 t2 0 a2x0 c2x0 v2x0 :=
  select (by decide +kernel : joint t1 t2 0 a2x0 c2x0 v2x0 = true)

theorem band001 : Band t1 t2 0 1 :=
  (single s2x0)

end Cov.PreJoin.All
