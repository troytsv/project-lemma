module

public import Lemma040.APBand
public import Lemma040.PJBookSmall
public import Lemma040.PJBookSix

@[expose] public section

set_option maxRecDepth 8192
set_option maxHeartbeats 7000000

namespace Cov.PreJoin.All
open Book

def a5x33 : List Nat := [34432,34560,59392,61440]
def c5x33 : List Nat := [0x140000000300030000000f3180,
    0x14000300030000000f2980,
    0x30003001400000000000f1b00,
    0x30003000000140000000f1a80]
def v5x33 : List Nat := [0x2dfedcba98765432101980,
    0x39fedcb9a8754321061a01,
    0x39f9a87edcb54321062181,
    0x88fdecb9a8743210652203,
    0xa9fedcba98732106548007]
theorem s5x33 : Selected t4 t5 33 a5x33 c5x33 v5x33 :=
  select (by decide +kernel : joint t4 t5 33 a5x33 c5x33 v5x33 = true)

def a5x34 : List Nat := [35456,41728,52224,61440]
def c5x34 : List Nat := [0x19000000000006000000123480,
    0x1900060000000000121d00,
    0x600190000000000121700,
    0x6000000000019000000121680]
def v5x34 : List Nat := [0x8fedcba98765432101580,
    0xcfedcba98754321061601,
    0xcfdec98ba754321061901,
    0xcfd98ecb7a54321062481,
    0x5cfedcba98743210652803,
    0xcf9d8b7eca54321064181,
    0x5cfdec98ba743210654203,
    0xabfedcba98732106548007]
theorem s5x34 : Selected t4 t5 34 a5x34 c5x34 v5x34 :=
  select (by decide +kernel : joint t4 t5 34 a5x34 c5x34 v5x34 = true)

def a5x35 : List Nat := [35584,41152,52224,61440]
def c5x35 : List Nat := [0xd000000000003000000093500,
    0xd00030000000000091c40,
    0x6001f00060000001828c0,
    0x600000006001f000000182b00]
def v5x35 : List Nat := [0x13fedcba89675432101540,
    0x55febadc76894321051841,
    0x58feb8dc76a954321018c0,
    0x6cfecdb89a675432101940,
    0x55fedcba89764321052501,
    0x6cfeb8cd679a5432102540,
    0x58fedcb8a9765432102700,
    0x59fedcba98763210542803,
    0x6dfeb8dc659a4321072841,
    0x6dfedcb89a654321072901,
    0x61d8f7b69ace5432102940,
    0x83fedcba89674321054141,
    0x8cfeb8dc67a954321041c0,
    0x8cfedcb8a9675432104340,
    0xa7fedcba98762105438007,
    0xb3fbe8a976cd3210548043,
    0xb3fba9e8cd763210548103,
    0xb2fedcba89674321058141]
theorem s5x35 : Selected t4 t5 35 a5x35 c5x35 v5x35 :=
  select (by decide +kernel : joint t4 t5 35 a5x35 c5x35 v5x35 = true)

theorem band018 : Band t4 t5 33 36 :=
  (splice (single s5x33) (splice (single s5x34) (single s5x35)))

end Cov.PreJoin.All
