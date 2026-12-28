module

public import Lemma040.APBand
public import Lemma040.PJBookSmall
public import Lemma040.PJBookSix

@[expose] public section

set_option maxRecDepth 8192
set_option maxHeartbeats 7000000

namespace Cov.PreJoin.All
open Book

def a4x3 : List Nat := [15360,52224,61440]
def c4x3 : List Nat := [0x500000000000000035003,
    0x50000000000034403,
    0x5000000031403]
def v4x3 : List Nat := []
theorem s4x3 : Selected t3 t4 3 a4x3 c4x3 v4x3 :=
  select (by decide +kernel : joint t3 t4 3 a4x3 c4x3 v4x3 = true)

def a4x4 : List Nat := [18816,36352,61440]
def c4x4 : List Nat := [0x200090006b800,
    0x2000900069a00,
    0x20000000900067800,
    0x500035a00,
    0x200000000000900064e00,
    0x20000000900065880,
    0x200000000000900064a80]
def v4x4 : List Nat := [0xbfecdb9a7854321061281,
    0x9d8bc7afe65432101380,
    0xd98bcfe7a65432101680,
    0xdfecdba98743210651803,
    0x119d8bf76ce543210a1881,
    0x9ac9bf87ed65432101980,
    0x11d98bfce76543210a1a01,
    0x7b97cfae8d65432101a80,
    0x9ca9bfed8765432101e00,
    0xdcfe98b7a65432103280,
    0x3dcfeb9876543210a3801,
    0xcabfed879c65432103880,
    0xcbafed9c8765432103a00,
    0xdfba9ecd8743210654203,
    0x119f76d8bce543210a4281,
    0x9af87c9bed65432104380,
    0x3db98cfe76543210a4601,
    0xcad87bfe9c65432104680,
    0x159f87e65dc43210ba4803,
    0x16af98e76cd543210b4881,
    0xfbd76fae98543210c4a01,
    0x11dfce98b76543210a5201,
    0x7bfae97c8d65432105280,
    0xcbd9cafe8765432105600,
    0xfbfaed7698543210c5801,
    0x9cfeda9b8765432107200,
    0xdbfa9e87cd43210658083,
    0x3bd98c76fe543210a8181,
    0x11f976dce8b543210a8281,
    0xcda87b9cfe65432108380,
    0x9fa87ced9b65432108680,
    0x15f987edc6543210ba8803,
    0xfdb76f98ae543210c8881,
    0x16fa98ecd76543210b8a01,
    0x11fdce9768b543210a9081,
    0xcdb9ca87fe65432109180,
    0x7fbae98d7c65432109280,
    0xffbaed9876543210c9801,
    0x9fceda879b6543210b080,
    0x15fedc9876543210bac003,
    0xfdf98b76ae543210cc081,
    0xffd98bae76543210cc201,
    0x16fecda9876543210bd001]
theorem s4x4 : Selected t3 t4 4 a4x4 c4x4 v4x4 :=
  select (by decide +kernel : joint t3 t4 4 a4x4 c4x4 v4x4 = true)

def a4x5 : List Nat := [33216,36352,61440]
def c4x5 : List Nat := [0x200090006b200,
    0x2000900069600,
    0x2000000090006b040,
    0x500039240,
    0x200000000000900068640,
    0x200000009000690c0,
    0x2000000000009000682c0]
def v4x5 : List Nat := [0xdba9f87e65d43210c1241,
    0x3b98d76cafe54321012c0,
    0x3b98dafe76c5432101640,
    0x3bafe98d76c5432103240,
    0x19fedcba98762105438007,
    0x1af987654dce3210ba8043,
    0x1bfa98765ced43210b80c1,
    0x1af987dce6543210ba8203,
    0x1cf765bae98d43210c8241,
    0x1bfa98ced76543210b8601,
    0x1afdce9876543210ba9003,
    0x1cfbae76598d43210c9041,
    0x1cfbae98d76543210c9201,
    0x1bfceda9876543210bb001]
theorem s4x5 : Selected t3 t4 5 a4x5 c4x5 v4x5 :=
  select (by decide +kernel : joint t3 t4 5 a4x5 c4x5 v4x5 = true)

theorem band004 : Band t3 t4 3 6 :=
  (splice (single s4x3) (splice (single s4x4) (single s4x5)))

end Cov.PreJoin.All
