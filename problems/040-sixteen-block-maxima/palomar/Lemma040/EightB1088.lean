module

public import Lemma040.EightTable

@[expose] public section

namespace Eight.Table
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 12000000

def ext1088 : List Pos := [⟨14,[15,23,225,801,1122,1348,312]⟩,
  ⟨4,[33600,33664,52224,61440,17665,5378,5636,21000]⟩,
  ⟨4,[33600,33664,52224,61440,17665,5378,5636]⟩,
  ⟨14,[15,23,225,801,1122,2370,312]⟩,
  ⟨14,[15,51,197,785,1108,1410,344]⟩,
  ⟨14,[15,51,197,785,1108,1410,360]⟩,
  ⟨14,[15,51,197,785,1108,1410,408]⟩,
  ⟨14,[15,51,197,785,1108,1410,664]⟩,
  ⟨14,[15,51,197,785,1108,1410,804]⟩,
  ⟨14,[15,51,197,785,1108,1410,834]⟩]

theorem links1088 : Linked ext1088 rows1088 := by
  unfold rows1088
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, True.intro⟩
  · exact via ⟨0,6,[4,4,2,2,2,2,0,2,2,0,2,0,0,0,0,0]⟩
      [] (by decide +kernel)
  · exact via ⟨0,6,[4,4,2,2,2,2,0,2,2,0,2,0,0,0,0,0]⟩
      [] (by decide +kernel)
  · exact via ⟨0,7,[3,2,5,2,2,2,3,1,0,2,4,0,0,0,0,0]⟩
      [] (by decide +kernel)
  · exact via ⟨0,4,[2,2,1,1,1,1,1,1,1,1,2,0,0,0,0,0]⟩
      [] (by decide +kernel)
  · exact via ⟨0,4,[2,1,1,1,2,1,1,1,1,1,1,1,0,0,0,0]⟩
      [] (by decide +kernel)
  · exact via ⟨0,8,[4,2,6,2,4,0,4,2,2,0,2,2,0,0,0,0]⟩
      [] (by decide +kernel)
  · exact via ⟨0,5,[3,2,3,2,1,1,2,1,1,0,1,1,0,0,0,0]⟩
      [] (by decide +kernel)
  · exact via ⟨0,6,[3,4,2,2,1,1,2,1,3,0,1,2,0,0,0,0]⟩
      [] (by decide +kernel)
  · exact via ⟨0,4,[2,2,1,1,1,1,1,1,1,1,1,1,0,0,0,0]⟩
      [] (by decide +kernel)
  · exact via ⟨0,5,[1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]⟩
      [0xdfedcba98765432100158,
       0xefedcba98765432100168,
       0xffedcba98765432100198,
       0x10fedcba98765432100298,
       0x11fedcba98765432100324,
       0x12fedcba98765432100342,
       0x8fedcba98765432100498,
       0x7fedcba98765432100524,
       0x6fedcba98765432100624,
       0x5fedcba98765432100642,
       0x9fedcb2431a9876050682,
       0x4fedcba98765432100898,
       0x3fedcba98765432100914,
       0x2fedcba98765432100924,
       0x1fedcba98765432100942,
       0xfedcba98765432100a42,
       0x4fedbca98765432101098,
       0x3fedbca98765432101114,
       0x2fedbca98765432101124,
       0x1fedbca98765432101142,
       0xfedbca98765432101242,
       0x4febdca98765432102098,
       0x3febdca98765432102114,
       0x2febdca98765432102124,
       0x1febdca98765432102142,
       0xfebdca98765432102242,
       0x4fbedca98765432104098,
       0x3fbedca98765432104114,
       0x2fbedca98765432104124,
       0x1fbedca98765432104142,
       0xfbedca98765432104242,
       0x4bfedca98765432108098,
       0x3bfedca98765432108114,
       0x2bfedca98765432108124,
       0x1bfedca98765432108142,
       0xbfedca98765432108242] (by decide +kernel)
  · exact via ⟨0,7,[3,2,2,2,5,2,4,0,1,1,2,2,0,0,0,0]⟩
      [] (by decide +kernel)
  · exact via ⟨0,5,[2,1,2,1,3,1,2,1,1,1,2,1,0,0,0,0]⟩
      [] (by decide +kernel)
  · exact via ⟨0,6,[2,0,0,0,0,0,2,2,4,2,0,2,2,0,2,4]⟩
      [] (by decide +kernel)
  · exact via ⟨1,1,[4,0,2,0,0,0,0,0,0,2,2,0,4,2,0,0]⟩
      [0xfedcba987654321012c0,
       0xeec39a08fdb5472161308,
       0xeec39a08fdb5742161310,
       0xeec39a08fdb7542161320,
       0xbe2cf6891a543d701502,
       0xbf68e2c9a15437d02304] (by decide +kernel)
  · exact via ⟨0,5,[1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]⟩
      [0x8fedc95b831a470620168,
       0x8fedcba98765432100582,
       0x8fedcab76983254100a42,
       0x543021dca97e6b8f1142,
       0x540321dca97e6b8f2142,
       0x504321dca97e6b8f4142,
       0x54321dca97e6b8f8142] (by decide +kernel)
  · exact via ⟨0,7,[3,2,5,2,2,2,3,1,2,0,2,2,0,0,0,0]⟩
      [] (by decide +kernel)
  · exact via ⟨0,8,[6,4,4,2,4,2,2,2,2,2,0,0,0,0,0,0]⟩
      [] (by decide +kernel)
  · exact via ⟨0,7,[5,3,4,2,3,1,2,2,2,2,0,0,0,0,0,0]⟩
      [] (by decide +kernel)
  · exact via ⟨0,7,[5,3,4,2,3,1,2,2,2,2,0,0,0,0,0,0]⟩
      [] (by decide +kernel)
  · exact via ⟨0,8,[6,4,4,2,4,2,2,2,2,2,0,0,0,0,0,0]⟩
      [] (by decide +kernel)
  · exact via ⟨0,6,[4,3,2,1,4,2,1,1,2,2,0,0,0,0,0,0]⟩
      [] (by decide +kernel)
  · exact via ⟨0,7,[3,2,5,2,2,2,3,1,2,0,4,0,0,0,0,0]⟩
      [] (by decide +kernel)
  · exact via ⟨0,5,[3,3,1,1,2,2,2,0,1,1,1,1,0,0,0,0]⟩
      [] (by decide +kernel)
  · exact via ⟨0,6,[4,4,2,2,2,2,2,0,2,0,0,2,0,0,0,0]⟩
      [] (by decide +kernel)
  · exact via ⟨0,4,[2,1,1,1,2,1,1,1,1,1,1,1,0,0,0,0]⟩
      [] (by decide +kernel)
  · exact via ⟨0,6,[4,4,2,2,2,2,2,0,2,0,0,2,0,0,0,0]⟩
      [] (by decide +kernel)
  · exact via ⟨0,7,[3,2,5,2,2,2,3,1,0,2,2,2,0,0,0,0]⟩
      [] (by decide +kernel)
  · exact via ⟨0,7,[3,2,2,2,5,2,4,0,1,1,2,0,2,0,0,0]⟩
      [] (by decide +kernel)
  · exact via ⟨0,7,[3,2,5,2,2,2,3,1,2,0,2,0,2,0,0,0]⟩
      [] (by decide +kernel)
  · exact via ⟨0,7,[3,5,1,1,2,2,4,0,2,2,0,2,2,0,0,0]⟩
      [] (by decide +kernel)
  · exact via ⟨0,8,[4,2,4,0,6,2,2,0,2,2,2,2,2,0,0,0]⟩
      [] (by decide +kernel)
  · exact via ⟨0,5,[1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]⟩
      [0xefedcba98765432100168,
       0xdfedcba98765432100198,
       0xcfedcba98765432100258,
       0xbfedcba98765432100268,
       0xafedcba98765432100324,
       0x9fedcba98765432100524,
       0x17fedcba98765432100582,
       0x8fedcba98765432100642,
       0x16fedcba89765432100682,
       0x7fedcba98765432100858,
       0x6fedcba98765432100898,
       0x5fedcba98765432100924,
       0x19fedcab67983254100a14,
       0x4fedcba98765432100a24,
       0x22fedc2b43a19876050a42,
       0x3fedcba98765432101058,
       0x11543201dca97e6b8f1114,
       0x2fedcba98765432101124,
       0x2154376d29bf1c0e8a1142,
       0x1fedcba98765432101242,
       0xfedcba98765432101814,
       0x3fecdba98765432102058,
       0x11542301dca97e6b8f2114,
       0x2fecdba98765432102124,
       0x2154736d29bf1c0e8a2142,
       0x1fecdba98765432102242,
       0xfecdba98765432102814,
       0x3fcedba98765432104058,
       0x11524301dca97e6b8f4114,
       0x2fcedba98765432104124,
       0x2157436d29bf1c0e8a4142,
       0x1fcedba98765432104242,
       0xfcedba98765432104814,
       0x3cfedba98765432108058,
       0x11254301dca97e6b8f8114,
       0x2cfedba98765432108124,
       0x2175436d29bf1c0e8a8142,
       0x1cfedba98765432108242,
       0xcfedba98765432108814] (by decide +kernel)

theorem merge1088
    (h0256 : Frontier rows0256)
    (h0288 : Frontier rows0288)
    (h1056 : Frontier rows1056) : Frontier rows1088 := by
  refine extend ?_ links1088
  unfold ext1088
  refine put (fetch h0256 0 rfl) ?_
  refine put (fetch h0288 26 rfl) ?_
  refine put (fetch h0288 28 rfl) ?_
  refine put (fetch h0288 31 rfl) ?_
  refine put (fetch h1056 26 rfl) ?_
  refine put (fetch h1056 27 rfl) ?_
  refine put (fetch h1056 28 rfl) ?_
  refine put (fetch h1056 29 rfl) ?_
  refine put (fetch h1056 30 rfl) ?_
  refine put (fetch h1056 31 rfl) ?_
  exact noItems

end Eight.Table
