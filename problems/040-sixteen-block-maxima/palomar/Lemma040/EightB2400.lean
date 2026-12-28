module

public import Lemma040.EightTable

@[expose] public section

namespace Eight.Table
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 12000000

def ext2400 : List Pos := [⟨4,[32824,33216,36352,61440,4680,9352,18696,5396,10340]⟩,
  ⟨4,[32824,33216,36352,61440,4680,9352,18696,5396,17506,8978]⟩,
  ⟨4,[32824,33216,36352,61440,4680,9352,18696,5396,17506,6305,17036,10324,39042]⟩,
  ⟨4,[32824,33216,36352,61440,4680,9352,18696,5396,17506,6305,17036,10324,50241]⟩]

theorem links2400 : Linked ext2400 rows2400 := by
  unfold rows2400
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, True.intro⟩
  · exact via ⟨13,13,[12,0,18,24,24,28,16,18,14,18,16,14,6,6,18,24]⟩
      [0x1f6789abcde5432101892] (by decide +kernel)
  · exact via ⟨13,13,[0,0,18,36,24,36,12,18,12,18,12,12,12,12,18,24]⟩
      [0x2f6789abcde5432101892,
       0xfedcba98765432104451,
       0x3fedcba98765432109882,
       0x4fedcba9876543210c441] (by decide +kernel)
  · exact via ⟨13,13,[0,0,6,36,24,36,12,18,6,18,24,6,18,18,18,36]⟩
      [0x3f6789abcde5432101892,
       0xfedcba98765432102854] (by decide +kernel)
  · exact via ⟨1,1,[0,0,0,4,4,4,2,2,2,0,0,0,0,0,0,2]⟩
      [] (by decide +kernel)
  · exact via ⟨16,16,[18,18,0,39,48,42,0,15,9,15,18,18,21,12,18,21]⟩
      [0xfedcba98765432102324] (by decide +kernel)
  · exact via ⟨3,3,[0,0,0,9,11,12,7,3,2,4,2,0,3,0,0,9]⟩
      [0xfedcba98765432109182] (by decide +kernel)
  · exact via ⟨3,3,[0,0,0,9,11,12,7,3,2,4,2,0,3,0,0,9]⟩
      [0x1fedcba98765432109182] (by decide +kernel)
  · exact via ⟨16,16,[9,0,0,45,48,51,27,18,15,21,18,12,15,9,0,42]⟩
      [0x1fedcba98765432104292,
       0xfedcba98765432104294,
       0x2fedcba98765432109182] (by decide +kernel)
  · exact via ⟨17,17,[0,6,0,48,60,60,18,36,18,0,18,6,6,18,6,48]⟩
      [0xfedcba98765432102321,
       0x4fedcba98765432102324] (by decide +kernel)
  · exact via ⟨1,1,[0,6,0,0,6,6,0,0,0,0,0,0,0,0,0,0]⟩
      [] (by decide +kernel)
  · exact via ⟨167,167,[48,108,0,450,492,456,204,234,204,84,150,108,156,150,192,396]⟩
      [0xfedcba987654321018a4,
       0x2fedcba98765432102321,
       0x6fedcba98765432102324,
       0x1fedcba98765432102854] (by decide +kernel)
  · exact via ⟨17,17,[0,0,0,54,48,42,24,24,18,12,18,18,18,12,18,48]⟩
      [0x3fedcba98765432102321,
       0xfedcba98765432102322,
       0x7fedcba98765432102324] (by decide +kernel)
  · exact via ⟨7,7,[0,0,6,18,24,33,6,6,0,6,12,3,0,3,6,18]⟩
      [] (by decide +kernel)
  · exact via ⟨1,1,[6,0,0,0,6,6,0,0,0,0,0,0,0,0,0,0]⟩
      [0xafedcba9876543210428c,
       0xfedcba9876543210c284] (by decide +kernel)
  · exact via ⟨7,7,[0,0,6,18,24,33,0,6,0,6,3,9,9,3,6,18]⟩
      [] (by decide +kernel)
  · exact via ⟨3,3,[0,0,0,9,11,12,3,7,3,0,3,1,1,3,0,9]⟩
      [0xcfedcba9876543210428c,
       0xfedcba9876543210c284] (by decide +kernel)
  · exact via ⟨9,9,[0,0,6,24,28,26,10,16,10,2,10,6,6,10,8,24]⟩
      [0x2fedcba98765432102321,
       0xfedcba98765432102322] (by decide +kernel)
  · exact via ⟨3,3,[0,0,0,9,9,8,3,4,3,1,3,3,3,3,4,9]⟩
      [0x3fedcba98765432102321,
       0x1fedcba98765432102322,
       0xfedcba98765432102324,
       0x11fdec786ab954321042a4] (by decide +kernel)
  · exact via ⟨8,8,[0,0,0,24,21,24,3,9,6,9,12,6,9,9,9,24]⟩
      [0x13f6789abcde5432101892,
       0xfedcba98765432102854] (by decide +kernel)
  · exact via ⟨3,3,[3,3,0,6,9,8,1,3,3,3,3,4,3,1,3,6]⟩
      [0x1fedcba98765432102854,
       0x10fedcba9876543210428c,
       0x13fdec786ab954321042a4,
       0xfedcba9876543210c284] (by decide +kernel)
  · exact via ⟨3,3,[3,0,0,6,8,9,2,4,3,3,4,2,3,3,3,9]⟩
      [0xfedcba9876543210188a,
       0x15f6789abcde5432101892,
       0x8fedcba98765432102852,
       0x2fedcba98765432102854] (by decide +kernel)
  · exact via ⟨3,3,[0,0,0,9,8,9,3,4,3,3,3,1,4,3,3,9]⟩
      [0x16f6789abcde5432101892,
       0xfedcba98765432102851,
       0x9fedcba98765432102852,
       0x3fedcba98765432102854] (by decide +kernel)
  · exact via ⟨17,17,[6,0,0,48,60,60,18,18,36,6,6,18,6,0,18,48]⟩
      [0xafedcba98765432102852,
       0x4fedcba98765432102854] (by decide +kernel)
  · exact via ⟨17,17,[12,0,12,40,48,44,18,22,22,12,20,12,12,12,20,38]⟩
      [0xfedcba987654321018a2,
       0x1fedcba98765432102322,
       0xbfedcba98765432102852] (by decide +kernel)
  · exact via ⟨5,5,[6,0,0,12,12,12,6,6,6,6,6,6,6,0,6,12]⟩
      [0x2fedcba98765432102322,
       0xfedcba98765432102324,
       0xcfedcba98765432102852,
       0x6fedcba98765432102854] (by decide +kernel)
  · exact via ⟨5,5,[0,0,0,15,12,15,6,6,6,6,6,3,6,3,6,15]⟩
      [0x1af6789abcde5432101892,
       0xfedcba98765432102851,
       0xdfedcba98765432102852,
       0x7fedcba98765432102854] (by decide +kernel)
  · exact via ⟨5,5,[0,0,6,12,12,18,4,6,2,6,8,4,2,4,6,12]⟩
      [] (by decide +kernel)
  · exact via ⟨5,5,[0,0,0,18,12,15,0,6,0,6,12,3,6,9,6,12]⟩
      [0xfedcba98765432102854,
       0x1bf768dcea9b5432102864,
       0x18369c7ad8be54f210a844] (by decide +kernel)
  · exact via ⟨3,3,[0,0,0,9,11,12,1,0,3,0,1,3,3,3,7,9]⟩
      [0x19fedcba9876543210428c,
       0xfedcba9876543210c284] (by decide +kernel)
  · exact via ⟨7,7,[0,0,6,18,24,30,6,0,6,0,6,6,6,6,12,18]⟩
      [0x1afedcba9876543210428c,
       0x3fedcba98765432104291,
       0xfedcba98765432104292,
       0x1fedcba9876543210c284] (by decide +kernel)
  · exact via ⟨2,2,[0,0,0,6,6,7,2,1,2,1,2,2,2,2,2,6]⟩
      [0x1bfedcba9876543210428c,
       0x4fedcba98765432104291,
       0x1fedcba98765432104292,
       0xfedcba98765432104294,
       0x1efdec786ab954321042a4,
       0x2fedcba9876543210c284] (by decide +kernel)
  · exact via ⟨31,31,[0,18,0,84,84,96,24,36,30,18,36,18,36,42,30,84]⟩
      [0x5369c7ad8be54f2102851,
       0xfedcba98765432102854,
       0x1cfedcba9876543210428c,
       0x5fedcba98765432104291,
       0x369c7ad8be54f2104294,
       0x1ffdec786ab954321042a4,
       0x3fedcba9876543210c284] (by decide +kernel)

theorem merge2400
    (h2368 : Frontier rows2368) : Frontier rows2400 := by
  refine extend ?_ links2400
  unfold ext2400
  refine put (fetch h2368 25 rfl) ?_
  refine put (fetch h2368 29 rfl) ?_
  refine put (fetch h2368 30 rfl) ?_
  refine put (fetch h2368 31 rfl) ?_
  exact noItems

end Eight.Table
