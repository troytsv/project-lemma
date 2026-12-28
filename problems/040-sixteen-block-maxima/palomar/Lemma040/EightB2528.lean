module

public import Lemma040.EightTable

@[expose] public section

namespace Eight.Table
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 12000000

def ext2528 : List Pos := [⟨4,[32824,33216,36352,61440,4680,9352,17488,8980,5410,8978]⟩,
  ⟨4,[32824,33216,36352,61440,4680,9352,17488,8980,5410,17058]⟩,
  ⟨4,[32824,33216,36352,61440,4680,9352,17488,8980,5410,17060,18697,49166]⟩,
  ⟨4,[32824,33216,36352,61440,4680,9352,17488,8980,5410,17060,18697,8977]⟩]

theorem links2528 : Linked ext2528 rows2528 := by
  unfold rows2528
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, True.intro⟩
  · exact via ⟨7,7,[0,0,0,12,12,12,12,12,12,12,12,12,6,6,6,18]⟩
      [0x2fedcba9876543210c00e] (by decide +kernel)
  · exact via ⟨5,5,[0,0,0,12,6,6,6,6,6,12,6,6,12,6,6,12]⟩
      [0xfedcba98765432102862] (by decide +kernel)
  · exact via ⟨10,10,[0,0,0,18,21,9,21,18,18,15,24,6,15,6,18,21]⟩
      [0x1fedcba98765432102862,
       0x4fedcba9876543210c00e] (by decide +kernel)
  · exact via ⟨83,83,[30,0,30,138,120,126,138,120,126,138,138,120,108,84,84,192]⟩
      [0x3fedcba98765432102312,
       0x2fedcba98765432102862,
       0x4fedcba987654321042a2,
       0xfedcba9876543210450a] (by decide +kernel)
  · exact via ⟨61,61,[12,0,18,108,90,96,90,78,84,114,96,108,90,60,66,150]⟩
      [0x7fedcba98765432102311,
       0x4fedcba98765432102312,
       0xfedcba98765432102461,
       0x3fedcba98765432102862,
       0x2fedcba98765432104292,
       0x5fedcba987654321042a2,
       0x1fedcba9876543210450a,
       0x6fedcba9876543210c00e] (by decide +kernel)
  · exact via ⟨5,5,[0,3,3,6,6,6,6,6,6,9,9,9,6,9,6,12]⟩
      [] (by decide +kernel)
  · exact via ⟨17,17,[6,0,12,24,30,24,36,24,24,30,30,24,24,12,18,30]⟩
      [0x1fedcba98765432104909,
       0xfedcba9876543210a046] (by decide +kernel)
  · exact via ⟨7,7,[0,0,0,12,12,12,12,12,12,12,12,12,6,6,6,18]⟩
      [0xfedcba98765432109405,
       0x1fedcba9876543210a046] (by decide +kernel)
  · exact via ⟨11,11,[0,0,12,18,18,12,18,18,12,18,18,6,24,18,18,18]⟩
      [0xfedcba98765432102861,
       0x3fedcba98765432104909] (by decide +kernel)
  · exact via ⟨10,10,[0,6,6,18,18,15,18,12,9,18,18,12,12,9,15,18]⟩
      [0x4fedcba98765432104909,
       0xfedcba98765432109405,
       0x3fedcba9876543210a046] (by decide +kernel)
  · exact via ⟨5,5,[0,2,2,8,8,7,8,8,7,8,10,8,6,5,5,10]⟩
      [0x1fedcba98765432109405,
       0x4fedcba9876543210a046,
       0xfedcba9876543210c00e] (by decide +kernel)
  · exact via ⟨7,7,[0,0,0,12,12,12,12,12,12,12,12,12,6,6,6,18]⟩
      [0x2fedcba98765432109405,
       0xfedcba98765432109406,
       0x5fedcba9876543210a046,
       0x1fedcba9876543210c00e] (by decide +kernel)
  · exact via ⟨7,7,[0,4,0,12,12,8,12,16,12,14,14,10,4,12,4,14]⟩
      [] (by decide +kernel)
  · exact via ⟨1,1,[0,0,0,2,2,2,2,2,2,2,2,2,0,0,0,2]⟩
      [] (by decide +kernel)
  · exact via ⟨23,23,[12,20,0,28,28,40,36,32,52,36,20,40,26,22,18,50]⟩
      [0xfedcba98765432101894,
       0x2fedcba987654321042a4] (by decide +kernel)
  · exact via ⟨2,2,[1,0,0,3,3,3,4,3,4,3,3,3,2,2,2,5]⟩
      [0xfedcba98765432101892,
       0x1fedcba98765432101894,
       0x2fedcba98765432102292,
       0x10fedcba987654321042a2,
       0x3fedcba987654321042a4] (by decide +kernel)
  · exact via ⟨7,7,[0,1,0,10,15,12,13,12,6,9,17,5,9,12,9,16]⟩
      [0xfedcba9876543210490a] (by decide +kernel)
  · exact via ⟨4,4,[3,0,3,6,6,6,6,6,6,3,3,3,9,6,6,9]⟩
      [0xfedcba98765432102462] (by decide +kernel)
  · exact via ⟨13,13,[18,6,0,18,36,24,18,0,6,18,24,18,18,18,18,18]⟩
      [0x13fedcba987654321042a2,
       0x2fedcba9876543210490a] (by decide +kernel)
  · exact via ⟨7,7,[0,0,0,12,12,12,12,12,12,12,12,12,6,6,6,18]⟩
      [0x1fedcba98765432109405,
       0xfedcba9876543210a043] (by decide +kernel)
  · exact via ⟨4,4,[0,0,0,9,6,3,9,6,6,6,9,6,6,6,3,9]⟩
      [0xfedcba987654321042a1,
       0x15fedcba987654321042a2,
       0x8fedcba987654321042a4] (by decide +kernel)
  · exact via ⟨3,3,[0,4,0,5,4,4,3,4,3,6,3,6,4,5,4,6]⟩
      [] (by decide +kernel)
  · exact via ⟨1,1,[0,0,0,0,6,6,0,0,0,0,0,0,0,0,6,0]⟩
      [] (by decide +kernel)
  · exact via ⟨16,16,[0,0,0,0,54,36,24,0,21,12,24,27,15,9,48,48]⟩
      [0xfedcba9876543210428a] (by decide +kernel)
  · exact via ⟨113,113,[60,36,0,192,138,168,216,210,246,180,150,180,114,114,60,252]⟩
      [0xfedcba98765432101894,
       0x2fedcba98765432104292,
       0x19fedcba987654321042a2,
       0xcfedcba987654321042a4] (by decide +kernel)
  · exact via ⟨11,11,[4,12,0,12,18,20,14,4,16,16,14,16,16,16,22,20]⟩
      [0xfedcba98765432101891,
       0x1fedcba98765432101894,
       0xdfedcba987654321042a4] (by decide +kernel)
  · exact via ⟨14,14,[3,0,0,27,18,24,24,12,21,24,21,15,18,21,21,36]⟩
      [0x1fedcba98765432101891,
       0xfedcba98765432101892,
       0x2fedcba98765432101894,
       0x4fedcba98765432104292,
       0x1bfedcba987654321042a2,
       0xefedcba987654321042a4] (by decide +kernel)
  · exact via ⟨2,2,[0,0,0,4,3,2,3,2,2,3,4,3,4,4,3,5]⟩
      [0x5fedcba98765432104292,
       0xfedcba987654321042a1,
       0x1cfedcba987654321042a2,
       0xffedcba987654321042a4] (by decide +kernel)
  · exact via ⟨5,5,[0,0,0,6,6,6,6,6,6,6,6,6,12,12,12,12]⟩
      [] (by decide +kernel)
  · exact via ⟨59,59,[36,0,36,78,36,48,78,72,84,78,84,72,138,120,120,120]⟩
      [0xfedcba98765432101892,
       0x1dfedcba98765432102312,
       0x1fedcba98765432102862,
       0x1efedcba987654321042a2] (by decide +kernel)
  · exact via ⟨23,23,[0,0,0,42,36,24,36,18,24,36,42,36,48,42,36,60]⟩
      [0xfedcba987654321042a1,
       0x1ffedcba987654321042a2,
       0x12fedcba987654321042a4] (by decide +kernel)
  · exact via ⟨17,17,[12,0,0,30,30,18,42,18,24,30,30,12,30,18,24,30]⟩
      [0x3fedcba98765432102862,
       0xfedcba98765432102864,
       0x20fedcba987654321042a2,
       0x13fedcba987654321042a4] (by decide +kernel)

theorem merge2528
    (h2496 : Frontier rows2496) : Frontier rows2528 := by
  refine extend ?_ links2528
  unfold ext2528
  refine put (fetch h2496 13 rfl) ?_
  refine put (fetch h2496 28 rfl) ?_
  refine put (fetch h2496 30 rfl) ?_
  refine put (fetch h2496 31 rfl) ?_
  exact noItems

end Eight.Table
