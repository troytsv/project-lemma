module

public import Lemma040.APBand
public import Lemma040.PJBookSmall
public import Lemma040.PJBookSix

@[expose] public section

set_option maxRecDepth 8192
set_option maxHeartbeats 7000000

namespace Cov.PreJoin.All
open Book

def a3x0 : List Nat := [36352,61440]
def c3x0 : List Nat := [0x50003b200,
    0x500039600]
def v3x0 : List Nat := [0x4fdcea9b6543210871203,
    0x1d98bcfe76543210a1601,
    0xca9bfed8765432101e00,
    0x1dcfe98b76543210a3201,
    0x2bafe9dc8765432103600,
    0xcfeda9b8765432107200,
    0x5fedcba95432108768007,
    0x6f987dce6543210ba8203,
    0x7fa98ced76543210b8601,
    0x6fdce9876543210ba9003,
    0x8fbae98d76543210c9201,
    0x7fceda9876543210bb001]
theorem s3x0 : Selected t2 t3 0 a3x0 c3x0 v3x0 :=
  select (by decide +kernel : joint t2 t3 0 a3x0 c3x0 v3x0 = true)

def a3x1 : List Nat := [52224,61440]
def c3x1 : List Nat := [0x50000000000037001,
    0x5000000034c01]
def v3x1 : List Nat := [0x1fecdab76543210981403,
    0x2feabdc87654321091c01,
    0x2fedcab87654321093401,
    0x3fedcba98765432103c00,
    0x6efdcba65432109874007,
    0x8efbacd76543210984403,
    0x8efcdba76543210985003,
    0x9efcdab87654321095401,
    0xafedcba7654321098c003]
theorem s3x1 : Selected t2 t3 1 a3x1 c3x1 v3x1 :=
  select (by decide +kernel : joint t2 t3 1 a3x1 c3x1 v3x1 = true)

def a3x2 : List Nat := [59392,61440]
def c3x2 : List Nat := [0x50000000000033003,
    0x5000000032803]
def v3x2 : List Nat := [0xfedcb876543210a91803,
    0x7edfcb76543210a982007]
theorem s3x2 : Selected t2 t3 2 a3x2 c3x2 v3x2 :=
  select (by decide +kernel : joint t2 t3 2 a3x2 c3x2 v3x2 = true)

theorem band002 : Band t2 t3 0 3 :=
  (splice (single s3x0) (splice (single s3x1) (single s3x2)))

end Cov.PreJoin.All
