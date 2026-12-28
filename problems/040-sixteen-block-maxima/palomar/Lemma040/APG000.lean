module

public import Lemma040.APBand
public import Lemma040.PJBookSmall
public import Lemma040.PJBookSix

@[expose] public section

set_option maxRecDepth 8192
set_option maxHeartbeats 7000000

namespace Cov.PreJoin.All
open Book

def a1x0 : List Nat := []
def c1x0 : List Nat := []
def v1x0 : List Nat := [0xba9876543210fedc000f]
theorem s1x0 : Selected t0 t1 0 a1x0 c1x0 v1x0 :=
  select (by decide +kernel : joint t0 t1 0 a1x0 c1x0 v1x0 = true)

theorem band000 : Band t0 t1 0 1 :=
  (single s1x0)

end Cov.PreJoin.All
