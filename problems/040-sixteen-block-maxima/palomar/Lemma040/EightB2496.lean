module

public import Lemma040.EightTable

@[expose] public section

namespace Eight.Table
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 12000000

def ext2496 : List Pos := [⟨4,[32824,33216,36352,61440,4680,9352,17488,8980,5410,8978,10337]⟩,
  ⟨4,[32824,33216,36352,61440,4680,9352,17488,8980,5410,8978,10340,37894]⟩,
  ⟨4,[32824,33216,36352,61440,4680,9352,17488,8980,5410,8978,10340,49166]⟩,
  ⟨4,[32824,33216,36352,61440,4680,9352,17488,8980,5410,8978,10340,41030]⟩]

theorem links2496 : Linked ext2496 rows2496 := by
  unfold rows2496
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, True.intro⟩
  · exact via ⟨23,23,[12,12,0,36,42,36,42,36,36,36,42,36,12,24,18,48]⟩
      [0x1fedcba98765432109406,
       0x3fedcba9876543210a046,
       0x2fedcba9876543210c00e] (by decide +kernel)
  · exact via ⟨7,7,[0,0,0,12,12,12,12,12,12,12,12,12,6,6,6,18]⟩
      [0x2fedcba98765432109406,
       0xfedcba9876543210a043,
       0x4fedcba9876543210a046,
       0x3fedcba9876543210c00e] (by decide +kernel)
  · exact via ⟨11,11,[0,0,0,24,24,24,12,12,12,18,18,18,12,12,12,30]⟩
      [] (by decide +kernel)
  · exact via ⟨1,1,[0,0,0,0,6,0,0,0,6,6,0,0,0,6,0,0]⟩
      [] (by decide +kernel)
  · exact via ⟨1,1,[0,1,0,1,2,1,2,1,2,2,2,1,1,1,2,2]⟩
      [0xfedcba98765432101891,
       0x1fedcba98765432101894,
       0x4fedcba98765432102861,
       0x2fedcba98765432102864] (by decide +kernel)
  · exact via ⟨9,9,[0,2,0,8,24,10,14,18,28,18,14,10,2,18,8,20]⟩
      [0x5fedcba98765432102861,
       0x3fedcba98765432102864] (by decide +kernel)
  · exact via ⟨145,145,[0,120,72,120,312,240,192,168,264,180,180,132,186,186,282,318]⟩
      [0xfedcba98765432101891,
       0x6fedcba98765432102861,
       0x4fedcba98765432102864,
       0x1fedcba98765432104909] (by decide +kernel)
  · exact via ⟨21,21,[0,24,0,24,40,24,34,30,50,32,32,12,20,36,40,38]⟩
      [0x1fedcba98765432101891,
       0xfedcba98765432101894,
       0x7fedcba98765432102861,
       0x5fedcba98765432102864] (by decide +kernel)
  · exact via ⟨3,3,[0,0,0,3,7,3,4,6,8,5,5,3,2,6,4,8]⟩
      [0x8fedcba98765432102861,
       0xfedcba98765432102862,
       0x6fedcba98765432102864] (by decide +kernel)
  · exact via ⟨11,11,[0,6,6,12,24,12,12,18,24,18,18,6,12,24,18,24]⟩
      [0xfedcba98765432101891,
       0x9fedcba98765432102861,
       0x1fedcba98765432102862,
       0x7fedcba98765432102864,
       0x4fedcba98765432104909] (by decide +kernel)
  · exact via ⟨7,7,[0,6,6,12,12,6,6,12,12,12,12,6,6,18,6,12]⟩
      [0xfedcba987654321042a1,
       0x5fedcba98765432104909] (by decide +kernel)
  · exact via ⟨23,23,[0,12,12,30,42,24,42,36,42,42,42,30,30,30,24,42]⟩
      [0xbfedcba98765432102861,
       0x1fedcba987654321042a1,
       0x6fedcba98765432104909,
       0xfedcba9876543210c00e] (by decide +kernel)
  · exact via ⟨17,17,[0,12,6,24,30,18,24,30,36,30,30,24,18,24,12,36]⟩
      [0xcfedcba98765432102861,
       0xafedcba98765432102864,
       0x2fedcba987654321042a1,
       0xfedcba987654321042a4,
       0x7fedcba98765432104909,
       0x1fedcba9876543210c00e] (by decide +kernel)
  · exact via ⟨1,1,[0,1,0,1,3,1,2,1,2,2,2,1,1,1,1,2]⟩
      [0xdfedcba98765432102861,
       0xbfedcba98765432102864,
       0x3fedcba987654321042a1,
       0x1fedcba987654321042a4,
       0x8fedcba98765432104909,
       0xfedcba9876543210490c,
       0x2fedcba9876543210c00e] (by decide +kernel)
  · exact via ⟨13,13,[0,8,8,20,24,18,20,16,14,8,16,8,30,24,28,26]⟩
      [] (by decide +kernel)
  · exact via ⟨9,9,[4,4,0,14,16,14,12,6,8,16,14,14,14,14,14,20]⟩
      [0xfedcba98765432109406] (by decide +kernel)
  · exact via ⟨7,7,[0,0,0,12,12,12,12,12,12,12,12,12,6,6,6,18]⟩
      [0x1fedcba98765432109406,
       0xfedcba9876543210a043] (by decide +kernel)
  · exact via ⟨17,17,[12,12,0,24,39,30,33,18,24,27,30,27,6,12,15,33]⟩
      [] (by decide +kernel)
  · exact via ⟨7,7,[0,0,0,12,12,12,12,12,12,12,12,12,6,6,6,18]⟩
      [0xfedcba9876543210a043] (by decide +kernel)
  · exact via ⟨11,11,[0,0,0,24,24,24,12,12,12,18,18,18,12,12,12,30]⟩
      [] (by decide +kernel)
  · exact via ⟨4,4,[0,3,0,9,6,9,3,6,6,3,3,3,6,9,6,9]⟩
      [0x3fedcba98765432101891,
       0xfedcba98765432101894] (by decide +kernel)
  · exact via ⟨5,5,[0,6,0,6,6,6,6,12,12,6,6,6,6,6,6,12]⟩
      [0x2fedcba98765432102861,
       0xfedcba98765432102864] (by decide +kernel)
  · exact via ⟨4,4,[0,2,0,8,5,7,6,5,6,6,7,4,4,7,6,9]⟩
      [0x5fedcba98765432101891,
       0xfedcba98765432101892,
       0x2fedcba98765432101894] (by decide +kernel)
  · exact via ⟨35,35,[0,0,0,66,60,60,60,42,48,48,78,36,24,54,60,84]⟩
      [0x6fedcba98765432101891,
       0x1fedcba98765432101892,
       0x3fedcba98765432101894] (by decide +kernel)
  · exact via ⟨7,7,[2,0,0,14,12,12,12,6,8,12,12,6,10,12,12,16]⟩
      [0x7fedcba98765432101891,
       0x2fedcba98765432101892,
       0x4fedcba98765432101894,
       0x1fedcba9876543210490a,
       0xfedcba9876543210490c] (by decide +kernel)
  · exact via ⟨5,5,[0,4,0,7,9,8,9,3,4,10,10,6,8,7,9,10]⟩
      [0x8fedcba98765432101891,
       0xfedcba98765432104909] (by decide +kernel)
  · exact via ⟨11,11,[0,6,6,18,18,18,12,12,12,18,18,18,12,18,12,24]⟩
      [0xfedcba9876543210a043] (by decide +kernel)
  · exact via ⟨25,25,[0,12,12,36,36,36,36,36,36,42,42,42,24,24,36,54]⟩
      [0xcfedcba98765432109406,
       0x1fedcba9876543210a043,
       0xfedcba9876543210a046] (by decide +kernel)
  · exact via ⟨7,7,[0,0,0,12,12,12,12,12,12,12,12,12,6,6,6,18]⟩
      [0xdfedcba98765432109406,
       0x2fedcba9876543210a043,
       0x1fedcba9876543210a046,
       0xfedcba9876543210c00e] (by decide +kernel)
  · exact via ⟨17,17,[0,18,0,24,24,18,24,24,18,36,30,18,36,24,24,36]⟩
      [] (by decide +kernel)
  · exact via ⟨5,5,[0,3,3,6,6,6,6,6,6,9,9,9,6,6,9,12]⟩
      [] (by decide +kernel)
  · exact via ⟨11,11,[0,0,0,18,18,18,12,12,12,24,24,24,12,12,12,30]⟩
      [] (by decide +kernel)

theorem merge2496
    (h2464 : Frontier rows2464) : Frontier rows2496 := by
  refine extend ?_ links2496
  unfold ext2496
  refine put (fetch h2464 24 rfl) ?_
  refine put (fetch h2464 28 rfl) ?_
  refine put (fetch h2464 30 rfl) ?_
  refine put (fetch h2464 31 rfl) ?_
  exact noItems

end Eight.Table
