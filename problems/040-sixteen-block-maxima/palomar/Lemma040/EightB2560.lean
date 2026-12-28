module

public import Lemma040.EightTable

@[expose] public section

namespace Eight.Table
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 12000000

def ext2560 : List Pos := [⟨4,[32824,33216,36352,61440,4680,9352,17488,8980,5410,8978]⟩,
  ⟨4,[32824,33216,36352,61440,4680,9352,17488,8980,5410,17058]⟩,
  ⟨4,[32824,33216,36352,61440,4680,9352,17488,8980,5410,4754]⟩,
  ⟨4,[32824,33216,36352,61440,4680,9352,17488,8980,5410,17060]⟩,
  ⟨4,[32824,33216,36352,61440,4680,9352,17488,8980,5410,10337]⟩,
  ⟨4,[32824,33216,36352,61440,4680,9352,17488,8980,5410,18697,10338]⟩,
  ⟨4,[32824,33216,36352,61440,4680,9352,17488,8980,5410,18697,10340]⟩,
  ⟨4,[32824,33216,36352,61440,4680,9352,17488,8980,5410,18697,8801]⟩]

theorem links2560 : Linked ext2560 rows2560 := by
  unfold rows2560
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, True.intro⟩
  · exact via ⟨19,19,[10,0,0,29,30,12,29,26,28,26,33,17,41,30,40,45]⟩
      [0x7fedcba98765432102261,
       0x4fedcba98765432102861,
       0x5fedcba98765432102862,
       0x6fedcba98765432102864,
       0x1fedcba987654321042a2,
       0x3fedcba987654321042a4] (by decide +kernel)
  · exact via ⟨11,11,[0,0,0,18,18,6,18,18,18,12,24,12,18,18,18,30]⟩
      [0x8fedcba98765432102261,
       0x5fedcba98765432102861,
       0x6fedcba98765432102862,
       0x7fedcba98765432102864,
       0xfedcba987654321042a1,
       0x2fedcba987654321042a2,
       0x4fedcba987654321042a4] (by decide +kernel)
  · exact via ⟨7,7,[0,6,2,12,12,6,14,8,10,8,14,10,12,10,8,12]⟩
      [0x3fedcba987654321042a2,
       0x5fedcba987654321042a4] (by decide +kernel)
  · exact via ⟨7,7,[0,0,0,12,12,12,12,12,12,12,12,12,6,6,6,18]⟩
      [0xfedcba98765432109406] (by decide +kernel)
  · exact via ⟨29,29,[12,12,0,42,48,42,60,42,48,48,42,42,30,30,30,60]⟩
      [] (by decide +kernel)
  · exact via ⟨7,7,[0,0,0,12,12,12,12,12,12,12,12,12,6,6,6,18]⟩
      [0xfedcba9876543210a043] (by decide +kernel)
  · exact via ⟨11,11,[0,6,0,18,18,12,24,12,18,18,18,18,18,12,12,24]⟩
      [0x2fedcba987654321014a4,
       0xfedcba987654321042a1,
       0x7fedcba987654321042a2,
       0x9fedcba987654321042a4] (by decide +kernel)
  · exact via ⟨1,1,[0,0,0,0,0,0,0,6,6,0,0,0,0,6,0,0]⟩
      [] (by decide +kernel)
  · exact via ⟨16,16,[0,0,0,24,0,21,0,54,36,12,24,27,15,48,9,48]⟩
      [0xfedcba98765432102252] (by decide +kernel)
  · exact via ⟨61,61,[36,0,60,60,60,66,60,144,108,60,108,78,84,102,60,102]⟩
      [0x9fedcba98765432102312,
       0xdfedcba98765432102861,
       0x2fedcba98765432102862,
       0xafedcba987654321042a2,
       0x7fedcba98765432104909,
       0xfedcba9876543210490a] (by decide +kernel)
  · exact via ⟨16,16,[3,0,0,21,21,24,21,33,21,24,30,21,21,30,12,42]⟩
      [0xbfedcba987654321042a2,
       0xdfedcba987654321042a4,
       0x8fedcba98765432104909,
       0x1fedcba9876543210490a,
       0xfedcba9876543210490c] (by decide +kernel)
  · exact via ⟨11,11,[0,0,0,24,12,12,18,18,18,18,18,18,18,18,6,30]⟩
      [0xfedcba987654321042a1,
       0xcfedcba987654321042a2,
       0xefedcba987654321042a4] (by decide +kernel)
  · exact via ⟨5,5,[0,0,2,12,6,6,8,10,6,10,10,6,8,6,4,10]⟩
      [0x10fedcba98765432102861,
       0x5fedcba98765432102862,
       0xfedcba98765432102864] (by decide +kernel)
  · exact via ⟨17,17,[12,0,0,27,27,9,36,30,36,27,27,15,30,18,24,36]⟩
      [0xfedcba987654321014a4,
       0x11fedcba98765432102861,
       0x6fedcba98765432102862,
       0x1fedcba98765432102864,
       0xefedcba987654321042a2,
       0x10fedcba987654321042a4] (by decide +kernel)
  · exact via ⟨5,5,[0,0,0,9,9,3,12,6,9,9,9,6,9,6,6,12]⟩
      [0x1fedcba987654321014a4,
       0x12fedcba98765432102861,
       0x7fedcba98765432102862,
       0x2fedcba98765432102864,
       0xfedcba987654321042a1,
       0xffedcba987654321042a2,
       0x11fedcba987654321042a4] (by decide +kernel)
  · exact via ⟨8,8,[1,0,3,12,14,13,10,14,12,5,9,6,14,16,15,21]⟩
      [0x11fedcba98765432101292,
       0x13fedcba98765432102861,
       0xdfedcba98765432104909] (by decide +kernel)
  · exact via ⟨11,11,[0,0,12,18,18,18,12,12,12,12,12,0,24,24,24,30]⟩
      [0x1fedcba98765432101891,
       0xfedcba98765432101892,
       0x14fedcba98765432102861,
       0xefedcba98765432104909] (by decide +kernel)
  · exact via ⟨7,7,[0,0,6,12,12,0,18,0,6,18,18,12,18,6,6,18]⟩
      [0x15fedcba98765432102861,
       0xfedcba987654321042a1,
       0x14fedcba987654321042a4,
       0xffedcba98765432104909] (by decide +kernel)
  · exact via ⟨9,9,[0,11,0,16,21,23,11,15,12,8,19,7,0,13,8,19]⟩
      [0x3fedcba98765432101891,
       0x10fedcba98765432104909] (by decide +kernel)
  · exact via ⟨85,85,[0,48,48,168,138,162,96,150,132,120,126,84,90,120,78,168]⟩
      [0x4fedcba98765432101891,
       0x17fedcba98765432102861,
       0x11fedcba98765432104909,
       0xfedcba9876543210a043] (by decide +kernel)
  · exact via ⟨17,17,[0,18,18,18,24,30,18,24,30,24,18,12,24,24,24,24]⟩
      [0x5fedcba98765432101891,
       0x18fedcba98765432102861,
       0x12fedcba98765432104909,
       0x2fedcba98765432109405] (by decide +kernel)
  · exact via ⟨25,25,[0,0,36,36,36,48,42,30,36,36,36,18,30,42,36,42]⟩
      [0x6fedcba98765432101891,
       0xfedcba98765432101892,
       0x13fedcba98765432104909,
       0x1fedcba9876543210490a,
       0x3fedcba98765432109405] (by decide +kernel)
  · exact via ⟨41,41,[0,24,24,60,60,66,60,72,54,66,66,30,60,66,42,96]⟩
      [0x7fedcba98765432101891,
       0x1afedcba98765432102861,
       0x14fedcba98765432104909,
       0x2fedcba9876543210490a,
       0xfedcba9876543210490c] (by decide +kernel)
  · exact via ⟨50,50,[0,24,24,63,93,87,78,72,84,72,78,60,51,51,69,120]⟩
      [0x8fedcba98765432101891,
       0x1bfedcba98765432102861,
       0x15fedcba98765432104909] (by decide +kernel)
  · exact via ⟨8,8,[0,3,3,15,15,9,15,12,12,15,15,6,12,6,12,15]⟩
      [0x9fedcba98765432101891,
       0x1cfedcba98765432102861,
       0xfedcba98765432102862,
       0x1fedcba98765432102864,
       0x16fedcba98765432104909,
       0x6fedcba98765432109405] (by decide +kernel)
  · exact via ⟨73,73,[0,84,36,114,114,138,84,108,144,96,96,48,84,84,96,126]⟩
      [0xafedcba98765432101891,
       0xfedcba98765432101894,
       0x1dfedcba98765432102861,
       0x2fedcba98765432102864,
       0x17fedcba98765432104909,
       0x7fedcba98765432109405] (by decide +kernel)
  · exact via ⟨2,2,[0,3,0,3,3,3,3,3,3,3,3,0,3,3,3,3]⟩
      [0xbfedcba98765432101891,
       0x1fedcba98765432101894,
       0x1efedcba98765432102861,
       0x3fedcba98765432102864,
       0x18fedcba98765432104909,
       0xfedcba9876543210490c,
       0x8fedcba98765432109405] (by decide +kernel)
  · exact via ⟨29,29,[0,12,12,48,48,54,48,36,48,48,48,30,30,30,36,66]⟩
      [0xcfedcba98765432101891,
       0xfedcba98765432101892,
       0x2fedcba98765432101894,
       0x1ffedcba98765432102861,
       0x19fedcba98765432104909,
       0x9fedcba98765432109405] (by decide +kernel)
  · exact via ⟨5,5,[0,6,0,6,6,6,6,6,6,12,12,6,6,6,6,12]⟩
      [0xdfedcba98765432101891,
       0x3fedcba98765432101894,
       0x20fedcba98765432102861,
       0x5fedcba98765432102864,
       0x1afedcba98765432104909,
       0xfedcba9876543210490c] (by decide +kernel)
  · exact via ⟨11,11,[0,6,6,18,18,12,18,12,18,18,18,12,18,18,12,24]⟩
      [0xefedcba98765432101891,
       0x21fedcba98765432102861,
       0xfedcba987654321042a1,
       0x1efedcba987654321042a2,
       0x20fedcba987654321042a4,
       0x1bfedcba98765432104909] (by decide +kernel)
  · exact via ⟨7,7,[0,6,6,12,9,9,9,12,6,9,12,6,9,12,12,15]⟩
      [0xfcde534876b9a2014909] (by decide +kernel)
  · exact via ⟨11,11,[0,6,6,18,18,6,24,18,6,18,24,12,12,18,24,18]⟩
      [0x1fedcba98765432101522,
       0xfedcba98765432101524,
       0x1fcde534876b9a2014909] (by decide +kernel)

theorem merge2560
    (h2496 : Frontier rows2496)
    (h2528 : Frontier rows2528) : Frontier rows2560 := by
  refine extend ?_ links2560
  unfold ext2560
  refine put (fetch h2496 13 rfl) ?_
  refine put (fetch h2496 28 rfl) ?_
  refine put (fetch h2496 29 rfl) ?_
  refine put (fetch h2528 11 rfl) ?_
  refine put (fetch h2528 20 rfl) ?_
  refine put (fetch h2528 27 rfl) ?_
  refine put (fetch h2528 30 rfl) ?_
  refine put (fetch h2528 31 rfl) ?_
  exact noItems

end Eight.Table
