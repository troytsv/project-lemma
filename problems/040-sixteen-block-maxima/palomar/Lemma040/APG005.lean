module

public import Lemma040.APBand
public import Lemma040.PJBookSmall
public import Lemma040.PJBookSix

@[expose] public section

set_option maxRecDepth 8192
set_option maxHeartbeats 7000000

namespace Cov.PreJoin.All
open Book

def a4x6 : List Nat := [33664,52224,61440]
def c4x6 : List Nat := [0x900000002000000067080,
    0x90002000000064c80,
    0x500039480,
    0x30000000d00099180,
    0x300000000000d00098580]
def v4x6 : List Nat := [0x11fecdab76954321081481,
    0x6b98d7cafe65432101580,
    0xcdc9bfe87a65432101c80,
    0xcdcfe9b87a65432103480,
    0x15fedcba87943210654083,
    0xedb9876cfe543210a4181,
    0x4cba987fed65432104380,
    0xfdf98ce76b543210a4481,
    0x14df87ce9ba65432104580,
    0xfdfce9876b543210a5081,
    0x14dfce879ba65432105180,
    0x5bfae9d87c65432105480,
    0x1afedcba98732106548007,
    0x1ffedcba87943210658083,
    0x20fa9876ced543210b8181,
    0x1cfebacd76543210988403,
    0x23fb98ae76d543210c8481,
    0x1cfecdba76543210989003,
    0x23fbae9876d543210c9081,
    0x1efecdab87654321099401,
    0x1dfedcba7654321098c003]
theorem s4x6 : Selected t3 t4 6 a4x6 c4x6 v4x6 :=
  select (by decide +kernel : joint t3 t4 6 a4x6 c4x6 v4x6 = true)

def a4x7 : List Nat := [34560,59392,61440]
def c4x7 : List Nat := [0x900000002000000063101,
    0x90002000000062901]
def v4x7 : List Nat := [0x9fedcb87a654321091901,
    0xafedcb8a9765432101b00,
    0x16fdecb98a543210762103,
    0x17fdecb8a9654321072301,
    0x8cab98fed765432102700,
    0x1bfedcba98432107658007,
    0x20fedcb98a543210768103,
    0x21fedcb8a9654321078301]
theorem s4x7 : Selected t3 t4 7 a4x7 c4x7 v4x7 :=
  select (by decide +kernel : joint t3 t4 7 a4x7 c4x7 v4x7 = true)

def a4x8 : List Nat := [41728,52224,61440]
def c4x8 : List Nat := [0x500000000000000033401,
    0xd0003000000094d00,
    0x3000d000000092700]
def v4x8 : List Nat := [0x7fedcab89654321071501,
    0x13fced89ba765432101700,
    0x13fecdba89765432101d00,
    0xffedcab98543210762403,
    0x18fbea89cd654321072501,
    0x14fedcba87654321092c01,
    0x12dcb9fe8a765432102d00,
    0xffdec98ab543210764103,
    0x14fdec87ba654321094301,
    0x18febacd89654321074501,
    0x12dbc98afe765432104700,
    0x1cfedcba98432107658007,
    0x23fbea98cd543210768103,
    0x23febacd98543210768403,
    0x22fedcab89654321078501]
theorem s4x8 : Selected t3 t4 8 a4x8 c4x8 v4x8 :=
  select (by decide +kernel : joint t3 t4 8 a4x8 c4x8 v4x8 = true)

theorem band005 : Band t3 t4 6 9 :=
  (splice (single s4x6) (splice (single s4x7) (single s4x8)))

end Cov.PreJoin.All
