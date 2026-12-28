module

public import Lemma040.EightTable

@[expose] public section

namespace Eight.Table
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 12000000

def ext1248 : List Pos := [⟨15,[32872,32880,35200,36352,61440,6177,6210,10400]⟩,
  ⟨15,[32872,32880,35200,36352,61440,6177,10274,6336]⟩,
  ⟨15,[15,51,197,785,3137,4184,360]⟩,
  ⟨15,[15,51,197,785,3137,4184,834]⟩,
  ⟨15,[15,51,197,785,3137,4184,1300]⟩,
  ⟨15,[15,51,197,785,3137,4184,4418]⟩,
  ⟨15,[33104,34912,49536,36352,61440,18449,18450,6912]⟩]

theorem links1248 : Linked ext1248 rows1248 := by
  unfold rows1248
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, True.intro⟩
  · exact via ⟨0,5,[0,0,0,0,1,0,1,2,3,0,0,2,2,2,2,3]⟩
      [] (by decide +kernel)
  · exact via ⟨1,1,[0,0,0,0,6,0,0,0,0,0,0,6,0,0,6,6]⟩
      [0x2b51dfa9c07862e431904,
       0x2b51dfa9c0786e2431908,
       0x7fedcba98765432101b00,
       0x7fedcb9a8765432101d00,
       0x2b5d1fa9c07862e432904,
       0x2b5d1fa9c0786e2432908,
       0x7fecdba98765432102b00,
       0x7fecdb9a8765432102d00,
       0xfedcba98765432103900,
       0x2bfa951d78c062e434244,
       0x2bfa951d78c06e2434248,
       0x2bfa95d178c062e434444,
       0x2bfa95d178c06e2434448,
       0xfba9edc6587432104640,
       0x7fba9edc6587432105240,
       0x7fba9ecd6587432105440,
       0x7fb9aedc6587432106240,
       0x7fb9aecd6587432106440] (by decide +kernel)
  · exact via ⟨0,5,[1,1,0,0,1,2,2,0,1,1,1,3,1,0,1,3]⟩
      [] (by decide +kernel)
  · exact via ⟨0,7,[0,2,0,0,2,2,2,0,2,3,1,5,2,0,2,3]⟩
      [] (by decide +kernel)
  · exact via ⟨0,6,[0,2,0,0,4,2,2,0,2,2,0,2,0,0,4,2]⟩
      [] (by decide +kernel)
  · exact via ⟨0,6,[0,2,0,0,4,2,2,0,2,0,2,2,0,0,4,2]⟩
      [] (by decide +kernel)
  · exact via ⟨0,7,[4,0,0,0,1,2,5,0,1,2,2,2,0,0,4,3]⟩
      [] (by decide +kernel)
  · exact via ⟨0,5,[1,1,0,0,1,2,3,0,1,1,1,2,0,0,2,3]⟩
      [] (by decide +kernel)
  · exact via ⟨0,7,[2,0,2,0,1,2,5,0,1,2,2,2,0,0,4,3]⟩
      [] (by decide +kernel)
  · exact via ⟨0,7,[2,0,0,0,1,2,5,0,1,2,2,2,2,0,4,3]⟩
      [] (by decide +kernel)
  · exact via ⟨2,2,[0,6,0,0,3,0,0,3,0,6,3,6,0,6,6,0]⟩
      [] (by decide +kernel)
  · exact via ⟨1,1,[0,6,0,0,0,0,0,0,0,0,0,6,0,0,6,0]⟩
      [0x8fedcba98765432101901,
       0x7fedcba98765432101b00,
       0x8fecdba98765432102901,
       0x7fecdba98765432102b00,
       0x6fedcba98765432104230,
       0xbbfa9c167850d24e34244,
       0xbbfa9c167850d42e34248,
       0x5fedcba98765432104430,
       0x4fedcba98765432104441,
       0x3fedcba98765432104442,
       0x2fedcba98765432104444,
       0x2fedcba98765423104448,
       0xcbfa951d78c06243e4814,
       0xcbfa951d78c06423e4818,
       0x1fedcba98765432105440,
       0x1fecdba98765432106440,
       0xfecdba987654321012b0,
       0xfedcba987654321022b0] (by decide +kernel)
  · exact via ⟨0,5,[1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]⟩
      [0xefedcba98765432100168,
       0xefedcba89765432100268,
       0xffedcba98765432100342,
       0xefedc98ba547631200498,
       0x10fedcba98765432100514,
       0x10fedc98ba547631200542,
       0x10fedcba89765432100614,
       0x10fedc98ab547631200642,
       0xefedc89ba547631200898,
       0x10fedcab98765432100914,
       0x10fedc89ba547631200942,
       0x10fedcab89765432100a14,
       0x10fedc89ab547631200a42,
       0xffedc98ba547631200c14,
       0x11fedcba98765432101142,
       0x11fedcba89765432101242,
       0x11fedc98ba547631201414,
       0x11fedc89ba547631201814,
       0xa3210dca97e5b486f2058,
       0x3201dca97e5b486f2142,
       0x3201dc9a7e5b486f2242,
       0x3201a9dc5b7e468f2414,
       0x32019adc5b7e468f2814,
       0xa3120dca97e5b486f4058,
       0x3021dca97e5b486f4142,
       0x3021dc9a7e5b486f4242,
       0x3021a9dc5b7e468f4414,
       0x30219adc5b7e468f4814,
       0xa1320dca97e5b486f8058,
       0x321dca97e5b486f8142,
       0x321dc9a7e5b486f8242,
       0x321a9dc5b7e468f8414,
       0x3219adc5b7e468f8814] (by decide +kernel)
  · exact via ⟨0,7,[5,3,3,2,3,1,2,1,2,2,1,1,0,0,0,0]⟩
      [] (by decide +kernel)
  · exact via ⟨0,8,[6,4,3,2,4,2,2,1,2,2,1,1,0,0,0,0]⟩
      [] (by decide +kernel)
  · exact via ⟨0,7,[5,3,3,2,3,1,2,1,2,2,1,1,0,0,0,0]⟩
      [] (by decide +kernel)
  · exact via ⟨0,8,[6,4,3,2,4,2,2,1,2,2,1,1,0,0,0,0]⟩
      [] (by decide +kernel)
  · exact via ⟨0,7,[5,3,3,2,2,1,3,1,1,1,2,2,0,0,0,0]⟩
      [] (by decide +kernel)
  · exact via ⟨0,7,[5,2,2,1,3,1,3,1,2,2,2,2,0,0,0,0]⟩
      [] (by decide +kernel)
  · exact via ⟨0,8,[6,3,2,1,4,2,3,1,2,2,2,2,0,0,0,0]⟩
      [] (by decide +kernel)
  · exact via ⟨0,8,[6,2,3,1,3,1,4,2,2,2,2,2,0,0,0,0]⟩
      [] (by decide +kernel)
  · exact via ⟨0,7,[5,2,2,1,3,1,3,1,2,2,2,2,0,0,0,0]⟩
      [] (by decide +kernel)
  · exact via ⟨0,8,[6,2,3,1,3,1,4,2,2,2,2,2,0,0,0,0]⟩
      [] (by decide +kernel)
  · exact via ⟨0,7,[3,5,1,1,2,2,4,0,2,2,0,0,4,0,0,0]⟩
      [] (by decide +kernel)
  · exact via ⟨0,5,[1,0,0,0,2,1,3,1,2,2,0,1,1,0,1,3]⟩
      [] (by decide +kernel)
  · exact via ⟨0,4,[1,0,0,0,1,1,2,1,1,1,1,1,1,0,1,2]⟩
      [] (by decide +kernel)
  · exact via ⟨0,7,[4,0,0,0,1,0,1,2,5,0,0,4,2,2,2,3]⟩
      [] (by decide +kernel)
  · exact via ⟨0,5,[1,0,0,0,1,0,1,2,3,1,0,2,1,1,2,3]⟩
      [] (by decide +kernel)
  · exact via ⟨0,6,[2,0,0,0,2,2,4,0,2,2,0,2,0,0,2,4]⟩
      [] (by decide +kernel)
  · exact via ⟨0,6,[2,0,0,0,2,2,4,0,2,2,0,2,0,0,2,4]⟩
      [] (by decide +kernel)
  · exact via ⟨0,5,[1,0,0,0,1,2,2,0,1,1,2,3,1,0,1,3]⟩
      [] (by decide +kernel)
  · exact via ⟨1,1,[3,0,0,3,0,0,0,0,0,3,3,3,3,0,0,0]⟩
      [] (by decide +kernel)

theorem merge1248
    (h0672 : Frontier rows0672)
    (h1216 : Frontier rows1216) : Frontier rows1248 := by
  refine extend ?_ links1248
  unfold ext1248
  refine put (fetch h0672 17 rfl) ?_
  refine put (fetch h0672 22 rfl) ?_
  refine put (fetch h1216 27 rfl) ?_
  refine put (fetch h1216 28 rfl) ?_
  refine put (fetch h1216 29 rfl) ?_
  refine put (fetch h1216 30 rfl) ?_
  refine put (fetch h1216 31 rfl) ?_
  exact noItems

end Eight.Table
