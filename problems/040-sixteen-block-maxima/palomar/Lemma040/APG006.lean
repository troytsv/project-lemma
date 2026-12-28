module

public import Lemma040.APBand
public import Lemma040.PJBookSmall
public import Lemma040.PJBookSix

@[expose] public section

set_option maxRecDepth 8192
set_option maxHeartbeats 7000000

namespace Cov.PreJoin.All
open Book

def a4x9 : List Nat := [43520,52224,61440]
def c4x9 : List Nat := [0x500000000000000033401,
    0x50000000000031c01,
    0x5000000031a01]
def v4x9 : List Nat := [0x2fedcba97654321081601,
    0x5fedcba96543210871803,
    0x5febadc96543210872403,
    0x5fbead9c6543210874203,
    0x1efedcba95432108768007]
theorem s4x9 : Selected t3 t4 9 a4x9 c4x9 v4x9 :=
  select (by decide +kernel : joint t3 t4 9 a4x9 c4x9 v4x9 = true)

def a4x10 : List Nat := [49920,52224,61440]
def c4x10 : List Nat := [0x500000000000000033500,
    0x50000000000031d00,
    0x5000000031700]
def v4x10 : List Nat := [0x10fecdab89654321071501,
    0x1defdcba98432107654007]
theorem s4x10 : Selected t3 t4 10 a4x10 c4x10 v4x10 :=
  select (by decide +kernel : joint t3 t4 10 a4x10 c4x10 v4x10 = true)

theorem band006 : Band t3 t4 9 11 :=
  (splice (single s4x9) (single s4x10))

end Cov.PreJoin.All
