module

public import Lemma040.EightTable

@[expose] public section

namespace Eight.Table
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 12000000

def ext1152 : List Pos := [⟨14,[15,23,225,801,1122,1412,312]⟩,
  ⟨14,[15,23,225,801,1122,1412,1080]⟩,
  ⟨14,[15,51,197,785,1108,1410,1572]⟩,
  ⟨14,[15,51,197,785,1108,2370,2200]⟩,
  ⟨14,[15,51,197,785,1108,2370,2596]⟩,
  ⟨14,[15,51,197,785,1112,1316,360]⟩,
  ⟨14,[15,51,197,785,1112,1316,424]⟩,
  ⟨14,[15,51,197,785,1112,1316,450]⟩,
  ⟨14,[15,51,197,785,1112,1316,660]⟩,
  ⟨14,[15,51,197,785,1112,1316,680]⟩,
  ⟨14,[15,51,197,785,1112,1316,1346]⟩,
  ⟨14,[15,51,197,785,1112,1316,1410]⟩,
  ⟨14,[35136,49536,36352,61440,4865,10369,17473,9474]⟩,
  ⟨4,[35136,49536,36352,61440,4865,10369,17473]⟩,
  ⟨14,[15,51,197,785,1112,1316,2132]⟩,
  ⟨14,[15,51,197,785,1112,1316,2196]⟩,
  ⟨14,[35136,49536,36352,61440,4865,16962,6274,4868]⟩,
  ⟨14,[35136,49536,36352,61440,4865,16962,6274,5312]⟩,
  ⟨14,[35136,49536,36352,61440,4865,16962,6274,5378]⟩,
  ⟨14,[35136,49536,36352,61440,4865,16962,6274,10880]⟩,
  ⟨14,[35136,49536,36352,61440,4865,16962,6274,18435]⟩,
  ⟨14,[35136,49536,36352,61440,4865,16962,6274,18437]⟩,
  ⟨14,[35136,49536,36352,61440,4865,16962,6274,18948]⟩]

theorem links1152 : Linked ext1152 rows1152 := by
  unfold rows1152
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, True.intro⟩
  · exact via ⟨0,4,[1,1,0,0,0,0,1,0,1,2,2,2,1,0,1,2]⟩
      [] (by decide +kernel)
  · exact via ⟨1,1,[2,4,0,0,0,0,0,2,0,2,0,0,4,2,4,0]⟩
      [0x11fedcba98765432101304,
       0x11fedcba98765423101308,
       0x11fedcba98765243101310,
       0x11fedcba98762543101320,
       0x12fedcba987654321014c0,
       0x13fedcba98765432101502,
       0x12fba9edc86754321022c0,
       0x13fba9edc8675432102302,
       0xdfecdb9a8765432012502,
       0x14fedcba98765432102a80,
       0x15fedcba98765432104803,
       0x16fedcba98765432104805,
       0x16fedcba98765423104809,
       0x16fedcba98765243104811,
       0x16fedcba98762543104821,
       0x17fedcba98765432104a04,
       0x17fedcba98765423104a08,
       0x17fedcba98765243104a10,
       0x17fedcba98762543104a20,
       0xfedcba98765432104c01,
       0x14fba9edc8675432105440,
       0x17fba9edc8675432105804,
       0x17fba9edc8675423105808,
       0x17fba9edc8675243105810,
       0x17fba9edc8672543105820,
       0xfba9edc8675432106801] (by decide +kernel)
  · exact via ⟨0,5,[2,1,3,1,2,1,1,1,1,0,3,2,0,0,0,0]⟩
      [] (by decide +kernel)
  · exact via ⟨0,5,[2,1,3,1,2,1,1,1,1,0,1,2,2,0,0,0]⟩
      [] (by decide +kernel)
  · exact via ⟨0,5,[1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]⟩
      [0x9fedcba98765432100168,
       0x6fedcb83159704a620198,
       0xafedcba987654321001a8,
       0xbfedcba987654321001c2,
       0x6fedcb859314a70620264,
       0xafedcba76983254100268,
       0xcfedcba98765432100294,
       0xdfedcba987654321002a8,
       0xbfedcba76983254100342,
       0x5fedcb29843701a650498,
       0xefedcba98765432100542,
       0xffedcba98765432100582,
       0x5fedcb243981a70650624,
       0xffedcba76983254100642,
       0x11543210cd9a7e6b8f0682,
       0x12fedcba98765432100854,
       0x13fedcba98765432100894,
       0x12fedcba76983254100914,
       0x2543201dca97e6b8f0942,
       0x13fedcba76983254100a14,
       0x1fedcba98765432100c14,
       0x12fedbca98765432101054,
       0x13fedbca98765432101094,
       0x12fedbca76983254101114,
       0x2543021dca97e6b8f1142,
       0x13fedbca76983254101214,
       0x1fedbca98765432101414,
       0xfedcba98765432101814,
       0x12febdca98765432102054,
       0x13febdca98765432102094,
       0x12febdca76983254102114,
       0x2540321dca97e6b8f2142,
       0x13febdca76983254102214,
       0x1febdca98765432102414,
       0xfecdba98765432102814,
       0xfecbda98765432103014,
       0x12fbedca98765432104054,
       0x13fbedca98765432104094,
       0x12fbedca76983254104114,
       0x2504321dca97e6b8f4142,
       0x13fbedca76983254104214,
       0x1fbedca98765432104414,
       0xfcedba98765432104814,
       0xfcebda98765432105014,
       0xfcbeda98765432106014,
       0x12bfedca98765432108054,
       0x13bfedca98765432108094,
       0x12bfedca76983254108114,
       0x2054321dca97e6b8f8142,
       0x13bfedca76983254108214,
       0x1bfedca98765432108414,
       0xcfedba98765432108814,
       0xcfebda98765432109014,
       0xcfbeda9876543210a014,
       0xcbfeda9876543210c014] (by decide +kernel)
  · exact via ⟨0,6,[4,4,2,2,2,2,2,0,2,0,2,0,0,0,0,0]⟩
      [] (by decide +kernel)
  · exact via ⟨0,7,[5,3,3,1,4,2,2,2,2,2,0,0,0,0,0,0]⟩
      [] (by decide +kernel)
  · exact via ⟨0,8,[6,4,4,2,4,2,2,2,2,2,0,0,0,0,0,0]⟩
      [] (by decide +kernel)
  · exact via ⟨0,8,[6,4,4,2,4,2,2,2,2,2,0,0,0,0,0,0]⟩
      [] (by decide +kernel)
  · exact via ⟨0,6,[4,2,3,1,3,1,2,2,2,2,0,0,0,0,0,0]⟩
      [] (by decide +kernel)
  · exact via ⟨0,7,[5,3,4,2,3,1,2,2,2,2,0,0,0,0,0,0]⟩
      [] (by decide +kernel)
  · exact via ⟨0,8,[6,4,4,2,4,2,2,2,2,2,0,0,0,0,0,0]⟩
      [] (by decide +kernel)
  · exact via ⟨0,6,[4,2,3,1,3,1,2,2,2,2,0,0,0,0,0,0]⟩
      [] (by decide +kernel)
  · exact via ⟨0,6,[4,2,3,1,3,1,2,2,2,2,0,0,0,0,0,0]⟩
      [] (by decide +kernel)
  · exact via ⟨0,4,[2,2,1,1,1,1,1,1,1,1,2,0,0,0,0,0]⟩
      [] (by decide +kernel)
  · exact via ⟨0,6,[2,2,2,4,4,0,2,2,0,0,2,2,0,0,0,0]⟩
      [] (by decide +kernel)
  · exact via ⟨0,5,[2,3,1,1,1,1,2,1,3,0,1,2,0,0,0,0]⟩
      [] (by decide +kernel)
  · exact via ⟨0,4,[2,2,1,1,1,1,1,1,1,1,1,1,0,0,0,0]⟩
      [] (by decide +kernel)
  · exact via ⟨0,6,[4,2,4,2,2,0,2,2,0,0,2,2,0,0,0,0]⟩
      [] (by decide +kernel)
  · exact via ⟨0,5,[1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]⟩
      [0xcfedcba98765432100164,
       0xbfedcba98765432100168,
       0xafedcba987654321001a8,
       0x9fedcba98765432100294,
       0x8fedcba98765432100298,
       0x7fedcba987654321002a8,
       0x6fedcba987654321002c2,
       0x5fedcba98765432100342,
       0x1efedcba98765432100524,
       0x15fedcba67893254100614,
       0x20543210dc9a7e6b8f0624,
       0x4fedcba98765432100642,
       0x13fedcb2431a9876050682,
       0x16fedcab98675432100894,
       0x3fedcba98765432100898,
       0x17fedcab76893254100914,
       0x2fedcba98765432100942,
       0x1fedcba98765432100a42,
       0xfedcba98765432100c14,
       0x16fedacb98675432101094,
       0x3fedbca98765432101098,
       0x17fedacb76893254101114,
       0x2fedbca98765432101142,
       0x1fedbca98765432101242,
       0xfedbca98765432101414,
       0x16feadcb98675432102094,
       0x3febdca98765432102098,
       0x17feadcb76893254102114,
       0x2febdca98765432102142,
       0x1febdca98765432102242,
       0xfebdca98765432102414,
       0x16faedcb98675432104094,
       0x3fbedca98765432104098,
       0x17faedcb76893254104114,
       0x2fbedca98765432104142,
       0x1fbedca98765432104242,
       0xfbedca98765432104414,
       0x16afedcb98675432108094,
       0x3bfedca98765432108098,
       0x17afedcb76893254108114,
       0x2bfedca98765432108142,
       0x1bfedca98765432108242,
       0xbfedca98765432108414] (by decide +kernel)
  · exact via ⟨0,6,[2,2,2,4,4,0,2,2,0,0,2,2,0,0,0,0]⟩
      [] (by decide +kernel)
  · exact via ⟨0,7,[5,3,3,1,4,2,2,2,2,2,0,0,0,0,0,0]⟩
      [] (by decide +kernel)
  · exact via ⟨0,8,[6,4,4,2,4,2,2,2,2,2,0,0,0,0,0,0]⟩
      [] (by decide +kernel)
  · exact via ⟨0,6,[4,2,3,1,3,1,2,2,2,2,0,0,0,0,0,0]⟩
      [] (by decide +kernel)
  · exact via ⟨0,8,[6,4,4,2,4,2,2,2,2,2,0,0,0,0,0,0]⟩
      [] (by decide +kernel)
  · exact via ⟨0,7,[5,3,3,1,4,2,2,2,2,2,0,0,0,0,0,0]⟩
      [] (by decide +kernel)
  · exact via ⟨0,8,[6,4,4,2,4,2,2,2,2,2,0,0,0,0,0,0]⟩
      [] (by decide +kernel)
  · exact via ⟨0,6,[4,2,3,1,3,1,2,2,2,2,0,0,0,0,0,0]⟩
      [] (by decide +kernel)
  · exact via ⟨0,5,[3,3,1,1,2,2,2,0,1,1,1,1,0,0,0,0]⟩
      [] (by decide +kernel)
  · exact via ⟨0,6,[4,4,2,2,2,2,2,0,2,0,0,2,0,0,0,0]⟩
      [] (by decide +kernel)
  · exact via ⟨0,7,[3,5,1,1,2,2,4,0,2,2,0,4,0,0,0,0]⟩
      [] (by decide +kernel)
  · exact via ⟨0,6,[4,2,4,2,2,0,2,2,0,0,2,2,0,0,0,0]⟩
      [] (by decide +kernel)

theorem merge1152
    (h0256 : Frontier rows0256)
    (h1088 : Frontier rows1088)
    (h1120 : Frontier rows1120) : Frontier rows1152 := by
  refine extend ?_ links1152
  unfold ext1152
  refine put (fetch h0256 15 rfl) ?_
  refine put (fetch h0256 20 rfl) ?_
  refine put (fetch h1088 2 rfl) ?_
  refine put (fetch h1088 24 rfl) ?_
  refine put (fetch h1088 26 rfl) ?_
  refine put (fetch h1120 8 rfl) ?_
  refine put (fetch h1120 9 rfl) ?_
  refine put (fetch h1120 10 rfl) ?_
  refine put (fetch h1120 11 rfl) ?_
  refine put (fetch h1120 12 rfl) ?_
  refine put (fetch h1120 13 rfl) ?_
  refine put (fetch h1120 14 rfl) ?_
  refine put (fetch h1120 18 rfl) ?_
  refine put (fetch h1120 22 rfl) ?_
  refine put (fetch h1120 23 rfl) ?_
  refine put (fetch h1120 24 rfl) ?_
  refine put (fetch h1120 25 rfl) ?_
  refine put (fetch h1120 26 rfl) ?_
  refine put (fetch h1120 27 rfl) ?_
  refine put (fetch h1120 28 rfl) ?_
  refine put (fetch h1120 29 rfl) ?_
  refine put (fetch h1120 30 rfl) ?_
  refine put (fetch h1120 31 rfl) ?_
  exact noItems

end Eight.Table
