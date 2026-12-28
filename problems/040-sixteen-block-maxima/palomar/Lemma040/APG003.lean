module

public import Lemma040.APBand
public import Lemma040.PJBookSmall
public import Lemma040.PJBookSix

@[expose] public section

set_option maxRecDepth 8192
set_option maxHeartbeats 7000000

namespace Cov.PreJoin.All
open Book

def a4x0 : List Nat := [7680,59392,61440]
def c4x0 : List Nat := [0x900000002000000063003,
    0x90002000000062803]
def v4x0 : List Nat := [0x4fedcba96543210871803,
    0x8fedcb9a7654321081a01,
    0x9edfcb9a6543210872203,
    0xaedfcba97654321082601]
theorem s4x0 : Selected t3 t4 0 a4x0 c4x0 v4x0 :=
  select (by decide +kernel : joint t3 t4 0 a4x0 c4x0 v4x0 = true)

def a4x1 : List Nat := [11008,52224,61440]
def c4x1 : List Nat := [0x900000002000000067001,
    0x90002000000064c01,
    0x500033c00,
    0x30000000d00093900,
    0x300000000000d00092d00]
def v4x1 : List Nat := [0xfedcba89654321071501,
    0x1fedcba98765432101700,
    0x3fedcba98543210761803,
    0x6fedcba89654321071901,
    0xaa9cbf8ed765432101b00,
    0xcfeabdc87654321091c01,
    0x13ba9dfe8c765432101d00,
    0x3febadc98543210762403,
    0x6febadc89654321072501,
    0xaa9f8cbed765432102700,
    0xefedcba98543210762803,
    0x17a9f8e7cd6543210b2901,
    0x14bad9fe876543210c2c01,
    0xcfedcab87654321093401,
    0x13bafe9d8c765432103500,
    0x14bafed9876543210c3801,
    0x11efdcba89543210764103,
    0x69bd8c7fe6543210a4301,
    0x7efbacd79654321084501,
    0x13cf98deba765432104700,
    0xfefbadc76543210984803,
    0x18bf98ea7d6543210c4901,
    0x7efcdba79654321085101,
    0x13cfde98ba765432105300,
    0x2efcdab89765432105500,
    0x5efcdba87654321095801,
    0xfefdcba76543210986003,
    0x18bfea987d6543210c6101,
    0x5efbacd87654321096401,
    0x10fedcba7965432108c101]
theorem s4x1 : Selected t3 t4 1 a4x1 c4x1 v4x1 :=
  select (by decide +kernel : joint t3 t4 1 a4x1 c4x1 v4x1 = true)

def a4x2 : List Nat := [14848,52224,61440]
def c4x2 : List Nat := [0x500000000000000035003,
    0xd0003000000094c01,
    0x3000d000000091a01]
def v4x2 : List Nat := [0xcfecdba96543210871403,
    0x13baefd9c7654321081601,
    0x14baefd9c6543210871803,
    0x12fecdba97654321081c01,
    0xccdfeb9a6543210874203,
    0x13efbadc97654321084601,
    0x14efbadc96543210874803,
    0x12cdfeb9a7654321084a01]
theorem s4x2 : Selected t3 t4 2 a4x2 c4x2 v4x2 :=
  select (by decide +kernel : joint t3 t4 2 a4x2 c4x2 v4x2 = true)

theorem band003 : Band t3 t4 0 3 :=
  (splice (single s4x0) (splice (single s4x1) (single s4x2)))

end Cov.PreJoin.All
