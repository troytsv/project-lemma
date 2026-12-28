module

public import Lemma040.APBand
public import Lemma040.PJBookSmall
public import Lemma040.PJBookSix

@[expose] public section

set_option maxRecDepth 8192
set_option maxHeartbeats 7000000

namespace Cov.PreJoin.All
open Book

def a5x18 : List Nat := [11520,14848,52224,61440]
def c5x18 : List Nat := [0x19000000000006000000125101,
    0x1900060000000000124601,
    0x600190000000000121601,
    0x6000000000019000000121501]
def v5x18 : List Nat := [0x3fedcba98543210761403,
    0x6eefdcba98654321074301]
theorem s5x18 : Selected t4 t5 18 a5x18 c5x18 v5x18 :=
  select (by decide +kernel : joint t4 t5 18 a5x18 c5x18 v5x18 = true)

def a5x19 : List Nat := [11776,37632,52224,61440]
def c5x19 : List Nat := [0xd000000000003000000096101,
    0xd00030000000000094501,
    0x6001f0006000000188301,
    0x600000006001f000000182601]
def v5x19 : List Nat := [0x1ffedcab98543210761403,
    0x57fb8e9adc654321071501,
    0x33fedcab98654321071601,
    0x36baf9dec8654321072501,
    0x71fedcba98543210764203,
    0x56fb8ea9dc654321074301,
    0x58fb8ea9dc543210768203]
theorem s5x19 : Selected t4 t5 19 a5x19 c5x19 v5x19 :=
  select (by decide +kernel : joint t4 t5 19 a5x19 c5x19 v5x19 = true)

def a5x20 : List Nat := [11776,41344,52224,61440]
def c5x20 : List Nat := [0xd000000000003000000095280,
    0xd00030000000000094481,
    0x6001f0006000000188380,
    0x600000006001f000000182601]
def v5x20 : List Nat := [0x23fedcab97854321061481,
    0x56feb8cd7a965432101580,
    0x36edfcab97865432101680,
    0x9cbaf9dec8743210652403,
    0x61fedcab97854321062481,
    0x72fedcba97854321064281,
    0x74feb8dc7a965432104380,
    0x73fedcba98743210658203,
    0x8cfbe8a97cd54321068281]
theorem s5x20 : Selected t4 t5 20 a5x20 c5x20 v5x20 :=
  select (by decide +kernel : joint t4 t5 20 a5x20 c5x20 v5x20 = true)

theorem band013 : Band t4 t5 18 21 :=
  (splice (single s5x18) (splice (single s5x19) (single s5x20)))

end Cov.PreJoin.All
