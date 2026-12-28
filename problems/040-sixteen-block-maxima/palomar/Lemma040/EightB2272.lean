module

public import Lemma040.EightTable

@[expose] public section

namespace Eight.Table
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 12000000

def ext2272 : List Pos := [⟨3,[33216,36352,61440,4673,9282,8836,17537,32783,6282,17170,18532]⟩,
  ⟨3,[33216,36352,61440,4673,9282,8836,17537,32783,6282,17170,18516,5412]⟩,
  ⟨3,[33216,36352,61440,4673,9282,8836,17537,32783,6282,17170,18516,10529,17000]⟩]

theorem links2272 : Linked ext2272 rows2272 := by
  unfold rows2272
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, True.intro⟩
  · exact via ⟨5,5,[6,9,6,3,3,0,9,9,9,6,6,6,6,9,6,9]⟩
      [0x1fedcba98765432101524,
       0x2fedcba98765432104268,
       0xfedcba98765432104864] (by decide +kernel)
  · exact via ⟨13,13,[24,24,12,12,12,0,30,18,18,24,12,12,24,12,12,18]⟩
      [0x2fedcba98765432101524,
       0xfedcba98765432102921,
       0x1fedcba98765432104864] (by decide +kernel)
  · exact via ⟨203,203,[276,228,204,228,216,0,240,252,324,234,246,330,228,288,216,510]⟩
      [0xfedcba98765432104854] (by decide +kernel)
  · exact via ⟨7,7,[12,12,0,12,0,0,12,12,12,6,6,6,12,12,12,18]⟩
      [0xfedcba98765432101514,
       0x1fedcba98765432104854] (by decide +kernel)
  · exact via ⟨13,13,[24,12,18,12,12,0,24,18,12,30,12,12,24,18,12,24]⟩
      [0xfedcba98765432102921] (by decide +kernel)
  · exact via ⟨31,31,[36,48,36,24,0,24,72,48,48,60,36,24,42,54,30,42]⟩
      [0x3fedcba98765432104854,
       0xfedcba9876543210a019] (by decide +kernel)
  · exact via ⟨11,11,[21,15,9,12,0,6,27,18,15,24,15,6,21,12,12,15]⟩
      [0xfedcba98765432102921,
       0x4fedcba98765432104854,
       0x6fedcba98765432104864,
       0x1fedcba9876543210a019] (by decide +kernel)
  · exact via ⟨19,19,[12,36,24,12,0,0,30,42,54,36,24,24,12,24,24,42]⟩
      [0xfedcba98765432104268,
       0x5fedcba98765432104854,
       0x7fedcba98765432104864] (by decide +kernel)
  · exact via ⟨5,5,[6,8,7,6,2,0,9,10,11,7,6,6,6,7,2,9]⟩
      [0xfedcba98765432104322,
       0x6fedcba98765432104854,
       0x8fedcba98765432104864] (by decide +kernel)
  · exact via ⟨1,1,[0,2,2,0,0,0,2,2,2,2,2,2,0,2,0,2]⟩
      [0x2fedcba98765432104268] (by decide +kernel)
  · exact via ⟨5,5,[6,9,6,0,0,0,12,9,9,12,9,6,6,9,0,9]⟩
      [0x3fedcba98765432104268,
       0xfedcba9876543210484c,
       0x8fedcba98765432104854,
       0xafedcba98765432104864] (by decide +kernel)
  · exact via ⟨4,4,[4,7,5,4,0,0,8,8,7,6,6,3,6,6,4,8]⟩
      [0x2fedcba98765432102911,
       0xfedcba98765432102921,
       0x4fedcba98765432104268,
       0x9fedcba98765432104854,
       0xbfedcba98765432104864] (by decide +kernel)
  · exact via ⟨3,3,[3,5,4,2,0,0,6,6,6,5,5,4,3,5,2,6]⟩
      [0x5fedcba98765432104268,
       0xafedcba98765432104854,
       0xcfedcba98765432104864,
       0x7fedcba9876543210a019] (by decide +kernel)
  · exact via ⟨16,16,[18,27,18,6,0,0,33,30,30,30,27,18,21,30,9,33]⟩
      [0x6fedcba98765432104268,
       0xfedcba9876543210484c,
       0xbfedcba98765432104854,
       0xdfedcba98765432104864,
       0x8fedcba9876543210a019] (by decide +kernel)
  · exact via ⟨13,13,[12,24,18,12,12,0,18,24,18,24,18,18,12,18,12,24]⟩
      [0x2fedcba98765432101524,
       0xfedcba98765432102921,
       0x7fedcba98765432104268,
       0xefedcba98765432104864] (by decide +kernel)
  · exact via ⟨49,49,[60,66,48,60,48,0,66,60,72,24,66,60,60,102,72,120]⟩
      [0xfedcba98765432104312] (by decide +kernel)
  · exact via ⟨11,11,[12,18,18,0,0,0,24,24,18,18,18,12,12,24,12,18]⟩
      [0xfedcba9876543210a019] (by decide +kernel)
  · exact via ⟨23,23,[24,36,36,24,0,12,42,42,42,24,36,36,24,36,12,42]⟩
      [0x2fedcba98765432104312,
       0x2fedcba98764532104322,
       0xfedcba98765432104854] (by decide +kernel)
  · exact via ⟨3,3,[4,4,4,4,0,0,6,6,6,4,4,4,4,4,0,6]⟩
      [0x3fedcba98765432104312,
       0x3fedcba98764532104322,
       0x1fedcba98765432104854,
       0xfedcba98765432104864] (by decide +kernel)
  · exact via ⟨5,5,[3,15,3,0,0,0,12,9,9,0,9,9,9,9,6,9]⟩
      [] (by decide +kernel)
  · exact via ⟨4,4,[6,6,6,3,3,0,9,6,6,3,6,3,6,6,6,6]⟩
      [0xfedcba987654321018a2,
       0x1fedcba98765432102921,
       0x5fedcba98764532104322] (by decide +kernel)
  · exact via ⟨5,5,[6,6,6,6,6,0,6,6,6,6,12,6,6,6,6,6]⟩
      [0x2fedcba98765432102921,
       0x6fedcba98764532104322,
       0xfedcba98765432104864] (by decide +kernel)
  · exact via ⟨5,5,[6,6,6,6,6,0,6,6,6,6,12,6,6,6,6,6]⟩
      [0x3fedcba98765432102921,
       0x7fedcba98764532104322,
       0x1fedcba98765432104864] (by decide +kernel)
  · exact via ⟨2,2,[2,3,2,2,2,0,4,3,3,2,3,2,2,3,2,3]⟩
      [0x8fedcba98764532104322,
       0x2fedcba98765432104864] (by decide +kernel)
  · exact via ⟨13,13,[15,24,18,12,12,0,24,21,18,12,21,12,21,21,12,21]⟩
      [0x5fedcba98765432102921,
       0xfedcba98765432104258,
       0x9fedcba98764532104322,
       0x1fedcba98765432104708,
       0x3fedcba98765432104864,
       0x2fedcba98765432106308] (by decide +kernel)
  · exact via ⟨5,5,[6,6,8,6,0,0,10,10,6,6,8,6,8,6,6,10]⟩
      [0xfedcba98765432102911,
       0x6fedcba98765432102921,
       0xafedcba98765432104312,
       0xafedcba98764532104322] (by decide +kernel)
  · exact via ⟨19,19,[24,24,30,24,6,0,36,36,18,24,30,24,30,24,24,36]⟩
      [0xfedcba98765432101524,
       0x1fedcba98765432102911,
       0x7fedcba98765432102921,
       0xbfedcba98765432104312,
       0xbfedcba98764532104322] (by decide +kernel)
  · exact via ⟨5,5,[8,6,6,6,0,0,10,10,6,6,6,8,6,8,6,10]⟩
      [0xfedcba98765432101514,
       0xfedcba98764532101524,
       0xcfedcba98765432104312,
       0xcfedcba98764532104322] (by decide +kernel)
  · exact via ⟨19,19,[30,24,24,24,0,6,36,36,18,24,24,30,24,30,24,36]⟩
      [0x1fedcba98765432101514,
       0x1fedcba98764532101524,
       0xfedcba98765432102911,
       0xdfedcba98765432104312,
       0xdfedcba98764532104322] (by decide +kernel)
  · exact via ⟨3,3,[4,4,4,4,0,0,6,6,2,4,4,4,4,4,4,6]⟩
      [0x2fedcba98765432101514,
       0x2fedcba98764532101524,
       0xfedcba98764532102911,
       0xfedcba98765432102921,
       0xefedcba98765432104312,
       0xefedcba98764532104322] (by decide +kernel)
  · exact via ⟨5,5,[6,6,6,6,0,6,6,6,6,12,6,6,6,6,6,6]⟩
      [] (by decide +kernel)
  · exact via ⟨9,9,[12,4,22,0,0,12,12,14,12,26,0,16,8,14,12,16]⟩
      [0x1fedc876ba9543120150c,
       0x1fedcba9876543210188a] (by decide +kernel)

theorem merge2272
    (h2240 : Frontier rows2240) : Frontier rows2272 := by
  refine extend ?_ links2272
  unfold ext2272
  refine put (fetch h2240 25 rfl) ?_
  refine put (fetch h2240 30 rfl) ?_
  refine put (fetch h2240 31 rfl) ?_
  exact noItems

end Eight.Table
