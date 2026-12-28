module

public import Lemma040.EightTable

@[expose] public section

namespace Eight.Table
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 12000000

def ext1344 : List Pos := [⟨15,[32976,32992,36096,36352,61440,5185,6210,5252,4992]⟩,
  ⟨15,[32872,32880,35200,36352,61440,6177,8864,10306,18624]⟩,
  ⟨15,[32872,32880,35200,36352,61440,6177,10306,18592]⟩,
  ⟨15,[15,51,197,785,7169,1112,1172]⟩,
  ⟨15,[15,51,197,785,7169,1112,1176]⟩,
  ⟨15,[15,51,197,785,7169,1112,1300]⟩,
  ⟨15,[33064,34864,33216,36352,61440,4880,6216,10497]⟩,
  ⟨5,[33064,34864,33216,36352,61440,4880,6216]⟩,
  ⟨15,[15,51,197,785,7169,1112,1346]⟩,
  ⟨15,[33064,34864,33216,36352,61440,4704,5392,6401]⟩,
  ⟨5,[33064,34864,33216,36352,61440,4704,5392]⟩,
  ⟨15,[15,51,197,785,7169,1112,2132]⟩,
  ⟨15,[15,51,197,785,7169,1112,2136]⟩,
  ⟨15,[15,51,197,785,7169,1112,2196]⟩,
  ⟨15,[15,51,197,785,7169,1112,2200]⟩,
  ⟨15,[15,51,197,785,7169,1112,2324]⟩,
  ⟨15,[15,51,197,785,7169,1112,2370]⟩,
  ⟨15,[15,51,197,785,7169,1112,3092]⟩,
  ⟨15,[15,51,197,785,7169,1112,6164]⟩,
  ⟨15,[15,51,197,785,7169,1112,9236]⟩,
  ⟨15,[33064,34864,33216,36352,61440,6401,8976,4704]⟩]

theorem links1344 : Linked ext1344 rows1344 := by
  unfold rows1344
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, True.intro⟩
  · exact via ⟨0,6,[0,0,0,0,4,2,0,0,4,2,2,2,2,2,0,2]⟩
      [] (by decide +kernel)
  · exact via ⟨0,6,[0,0,0,0,4,2,0,0,4,2,2,2,0,4,0,2]⟩
      [] (by decide +kernel)
  · exact via ⟨0,7,[1,1,0,2,2,2,1,1,5,2,0,2,1,3,0,3]⟩
      [] (by decide +kernel)
  · exact via ⟨0,5,[1,0,0,1,2,1,1,1,3,2,0,1,1,1,1,2]⟩
      [] (by decide +kernel)
  · exact via ⟨0,6,[0,0,0,0,4,2,0,0,4,2,2,2,0,2,2,2]⟩
      [] (by decide +kernel)
  · exact via ⟨0,5,[2,0,0,1,1,1,1,1,3,1,0,2,1,1,1,2]⟩
      [] (by decide +kernel)
  · exact via ⟨0,5,[1,1,0,1,1,1,1,1,3,1,0,2,1,1,1,2]⟩
      [] (by decide +kernel)
  · exact via ⟨0,5,[1,0,0,1,1,1,2,1,3,1,0,2,1,1,1,2]⟩
      [] (by decide +kernel)
  · exact via ⟨0,5,[1,0,0,1,1,1,1,1,3,1,1,2,1,1,1,2]⟩
      [] (by decide +kernel)
  · exact via ⟨1,1,[0,0,0,0,0,0,2,2,2,2,2,2,2,2,2,2]⟩
      [] (by decide +kernel)
  · exact via ⟨1,1,[0,0,0,0,0,0,0,0,6,6,0,0,0,6,0,0]⟩
      [0x1efedcba98765432101260,
       0x1efedcba986754321012a0,
       0x9fedcba98765432101510,
       0xcb1d650cfa97e82431902,
       0xcb1d650cfa97e84231904,
       0x8fedcba98765432102510,
       0x10fecdba98765432102848,
       0x10fecdba98675432102888,
       0x7fedcba98765432102902,
       0x7fedcba98765431202904,
       0x6fedcba98765432104310,
       0x5fedcba98765432104510,
       0x4fedcba98765432104901,
       0x3fedcba98765432104902,
       0x3fedcba98765431204904,
       0x2fedcba98765432104940,
       0x2fedcba98675432104980,
       0x1fedcba98765432104d00,
       0xfedcba98675432101458,
       0xfedcba98765432101498] (by decide +kernel)
  · exact via ⟨0,5,[1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]⟩
      [0xefedcba98765432100494,
       0xffedcba98765432100498,
       0x10fedcba98765432100514,
       0x12210edca9764b385f0524,
       0x13fedcba98765432100542,
       0x15210edc769a384b5f0582,
       0x10fedcba89765432100614,
       0x12210edc9a764b385f0624,
       0x13fedcba89765432100642,
       0x15210edc679a384b5f0682,
       0x16fedcba98765432100854,
       0x17fedcba98765432100858,
       0x18fedcba98765432100894,
       0x19fedcba98765432100898,
       0x1afedcba98765432100914,
       0x1bfedcba98765432100942,
       0x1afedcba89765432100a14,
       0x1bfedcba89765432100a42,
       0x1cfedcba98765432100c14,
       0x16fedbca98765432101054,
       0x17fedbca98765432101058,
       0x18fedbca98765432101094,
       0x19fedbca98765432101098,
       0x1afedbca98765432101114,
       0x1bfedbca98765432101142,
       0x1afedbca89765432101214,
       0x1bfedbca89765432101242,
       0x1cfedbca98765432101414,
       0x1dfedcba98765432101814,
       0x1efedcba98765432102414,
       0x210ecd76a9384b5f2814,
       0x210ced76a9384b5f3014,
       0x1efdecba98765432104414,
       0x201ecd76a9384b5f4814,
       0x201ced76a9384b5f5014,
       0x1edfecba98765432108414,
       0x21ecd76a9384b5f8814,
       0x21ced76a9384b5f9014] (by decide +kernel)
  · exact via ⟨0,7,[5,2,3,1,2,1,2,2,1,1,2,2,2,0,0,0]⟩
      [] (by decide +kernel)
  · exact via ⟨0,6,[4,2,2,1,2,1,1,1,1,1,2,2,2,0,0,0]⟩
      [] (by decide +kernel)
  · exact via ⟨0,7,[3,5,2,2,1,1,2,2,4,0,4,0,0,0,0,0]⟩
      [] (by decide +kernel)
  · exact via ⟨0,4,[2,2,1,1,1,1,1,1,1,1,2,0,0,0,0,0]⟩
      [] (by decide +kernel)
  · exact via ⟨0,6,[4,2,3,1,2,1,2,2,1,1,1,1,1,0,0,0]⟩
      [] (by decide +kernel)
  · exact via ⟨0,4,[2,2,0,0,0,0,2,0,2,0,2,2,2,0,0,0]⟩
      [] (by decide +kernel)
  · exact via ⟨0,6,[4,2,2,1,3,1,1,1,2,2,1,1,1,0,0,0]⟩
      [] (by decide +kernel)
  · exact via ⟨0,5,[3,2,2,1,2,1,1,1,1,1,1,1,1,0,0,0]⟩
      [] (by decide +kernel)
  · exact via ⟨0,6,[4,2,2,1,2,1,1,1,1,1,2,2,2,0,0,0]⟩
      [] (by decide +kernel)
  · exact via ⟨0,7,[0,0,0,2,1,5,2,2,2,4,0,1,4,0,0,3]⟩
      [] (by decide +kernel)
  · exact via ⟨0,6,[0,0,0,2,2,4,2,0,2,2,0,2,2,0,0,4]⟩
      [] (by decide +kernel)
  · exact via ⟨0,4,[0,0,0,1,1,2,1,1,1,1,1,1,2,0,0,2]⟩
      [] (by decide +kernel)
  · exact via ⟨0,4,[0,0,0,1,1,2,1,1,1,1,1,1,2,0,0,2]⟩
      [] (by decide +kernel)
  · exact via ⟨4,4,[0,4,6,3,3,0,9,9,0,9,9,0,0,6,6,5]⟩
      [0x19cedf61b798a0235412a0,
       0x19cedf79861ba203541460,
       0xfedcba987654321014a0,
       0x1ab0c561dfa97e82432310,
       0x1ab0c5fa961d78e2432848,
       0x1abc0561dfa97e82434310,
       0x1abc05fa961d78e2434848] (by decide +kernel)
  · exact via ⟨0,8,[2,0,0,0,2,2,2,0,4,2,2,6,2,2,0,4]⟩
      [] (by decide +kernel)
  · exact via ⟨2,2,[3,0,0,0,0,0,6,3,3,6,3,3,6,0,3,3]⟩
      [] (by decide +kernel)
  · exact via ⟨1,1,[0,0,0,0,0,0,6,0,0,6,0,0,6,0,0,0]⟩
      [0xfedcba987654321044a1] (by decide +kernel)
  · exact via ⟨2,2,[3,0,0,0,0,0,3,3,3,3,3,3,6,3,3,6]⟩
      [0x7fedcba987654321012a0,
       0x6fedcba98765432101310,
       0x7fedc876ba95342101460,
       0x5fedcba987654321014a0,
       0x26fedcba98765432101510,
       0x6fedc876ba95342101848,
       0x26fedc876ba95342101888,
       0x3fedcba98765432101902,
       0x3fedcba98765431201904,
       0x31fedcba98765432102310,
       0x31fedc876ba95342102848,
       0x2fedcba98765432102940,
       0x2fedc876ba95342102b00,
       0x31fdecba98765432104310,
       0x31fdec876ba95342104848,
       0x2fdecba98765432104940,
       0x2fdec876ba95342104b00,
       0xfdecba98765431202312,
       0xfdecba98765432102314,
       0xfdec876ba9534120284a,
       0xfdec876ba9534210284c,
       0xfedcba98765431204312,
       0xfedcba98765432104314,
       0xfedc876ba9534120484a,
       0xfedc876ba9534210484c] (by decide +kernel)
  · exact via ⟨0,5,[1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]⟩
      [0x11fedcba98765432100454,
       0x26fedcba98765432100458,
       0x10fedcba98765432100494,
       0x28210edc76a9384b5f0498,
       0x11fedcba76983254100514,
       0x26fedcba76983254100524,
       0xffedcba98765432100582,
       0x10fedcba76983254100614,
       0x28210edca9764b385f0624,
       0xffedcba76983254100642,
       0xefedcba98765432100682,
       0xdfedcba98765432100854,
       0x2efedcab98765432100858,
       0xdfedcba76983254100914,
       0x2efedcab76983254100924,
       0xcfedcba98765432100942,
       0xbfedcba98765432100982,
       0xbfedcba76983254100a42,
       0xafedcba98765432100a82,
       0x9fedcba98765432100c14,
       0xdfedbca98765432101054,
       0x2efedacb98765432101058,
       0xdfedbca76983254101114,
       0x2efedacb76983254101124,
       0xcfedbca98765432101142,
       0xbfedbca98765432101182,
       0xbfedbca76983254101242,
       0xafedbca98765432101282,
       0x9fedbca98765432101414,
       0x210edca9764b385f2414,
       0x201edca9764b385f4414,
       0x21edca9764b385f8414] (by decide +kernel)
  · exact via ⟨0,6,[4,2,2,1,2,1,1,1,1,1,2,2,2,0,0,0]⟩
      [] (by decide +kernel)

theorem merge1344
    (h0160 : Frontier rows0160)
    (h0608 : Frontier rows0608)
    (h0672 : Frontier rows0672)
    (h1280 : Frontier rows1280)
    (h1312 : Frontier rows1312) : Frontier rows1344 := by
  refine extend ?_ links1344
  unfold ext1344
  refine put (fetch h0160 8 rfl) ?_
  refine put (fetch h0608 31 rfl) ?_
  refine put (fetch h0672 31 rfl) ?_
  refine put (fetch h1280 24 rfl) ?_
  refine put (fetch h1280 25 rfl) ?_
  refine put (fetch h1280 26 rfl) ?_
  refine put (fetch h1312 4 rfl) ?_
  refine put (fetch h1312 9 rfl) ?_
  refine put (fetch h1312 10 rfl) ?_
  refine put (fetch h1312 13 rfl) ?_
  refine put (fetch h1312 21 rfl) ?_
  refine put (fetch h1312 22 rfl) ?_
  refine put (fetch h1312 23 rfl) ?_
  refine put (fetch h1312 24 rfl) ?_
  refine put (fetch h1312 25 rfl) ?_
  refine put (fetch h1312 26 rfl) ?_
  refine put (fetch h1312 27 rfl) ?_
  refine put (fetch h1312 28 rfl) ?_
  refine put (fetch h1312 29 rfl) ?_
  refine put (fetch h1312 30 rfl) ?_
  refine put (fetch h1312 31 rfl) ?_
  exact noItems

end Eight.Table
