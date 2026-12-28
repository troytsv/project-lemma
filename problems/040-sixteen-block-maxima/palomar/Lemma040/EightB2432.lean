module

public import Lemma040.EightTable

@[expose] public section

namespace Eight.Table
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 12000000

def ext2432 : List Pos := [⟨4,[32824,33216,36352,61440,4680,9352,18696,5396,10340]⟩,
  ⟨4,[32824,33216,36352,61440,4680,9352,18696,5396,17506,8978]⟩,
  ⟨4,[32824,33216,36352,61440,4680,9352,18696,5396,17506,6305,17036]⟩,
  ⟨4,[32824,33216,36352,61440,4680,9352,18696,5396,17506,6305,17041]⟩,
  ⟨4,[32824,33216,36352,61440,4680,9352,18696,5396,17506,6305,8993,49796]⟩,
  ⟨4,[32824,33216,36352,61440,4680,9352,18696,5396,17506,6305,8993,10324]⟩,
  ⟨4,[32824,33216,36352,61440,4680,9352,18696,5396,17506,6305,8993,17042,6308]⟩]

theorem links2432 : Linked ext2432 rows2432 := by
  unfold rows2432
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, True.intro⟩
  · exact via ⟨7,7,[4,6,0,16,18,20,6,6,8,6,8,4,8,8,8,16]⟩
      [0x6fedcba987654321018a4,
       0x3369c7ad8be54f2102851,
       0x5fedcba98765432102854,
       0x2fedcba9876543210428c,
       0x5369c7ad8be54f2104294,
       0xfdec786ab954321042a4,
       0x4fedcba9876543210c284] (by decide +kernel)
  · exact via ⟨1,1,[0,0,0,3,2,3,1,1,1,1,2,1,1,1,1,3]⟩
      [0x4369c7ad8be54f2102851,
       0x369c7ad8be54f2102852,
       0x6fedcba98765432102854,
       0x4fedcba98765432104291,
       0xfedcba98765432104292,
       0x6369c7ad8be54f2104294] (by decide +kernel)
  · exact via ⟨11,11,[0,6,8,24,30,32,6,10,12,6,14,14,10,10,14,28]⟩
      [0xfedcba98765432102321,
       0x5369c7ad8be54f2102851,
       0x4fedcba9876543210428c,
       0x5fedcba98765432104291] (by decide +kernel)
  · exact via ⟨23,23,[0,24,12,42,60,60,24,24,30,12,24,30,24,12,30,60]⟩
      [0x1fedcba98765432102321,
       0xfedcba98765432102324,
       0x6369c7ad8be54f2102851,
       0x5fedcba9876543210428c,
       0x6fedcba98765432104291] (by decide +kernel)
  · exact via ⟨3,3,[0,0,0,9,9,8,3,4,3,1,3,3,3,3,4,9]⟩
      [0x2fedcba98765432102321,
       0xfedcba98765432102322,
       0x1fedcba98765432102324,
       0x4fdec786ab954321042a4] (by decide +kernel)
  · exact via ⟨11,11,[0,6,0,30,36,36,12,12,12,6,12,12,6,0,12,30]⟩
      [0x3fedcba98765432102321,
       0x8369c7ad8be54f2102851,
       0xfedcba98765432102854] (by decide +kernel)
  · exact via ⟨43,43,[0,36,24,96,108,120,42,42,54,36,48,48,48,24,48,102]⟩
      [0x4fedcba98765432102321,
       0x9369c7ad8be54f2102851,
       0x1fedcba98765432102854,
       0x9fedcba98765432104291] (by decide +kernel)
  · exact via ⟨13,13,[0,12,0,30,36,36,12,12,18,12,12,18,12,0,18,36]⟩
      [0x5fedcba98765432102321,
       0xfedcba98765432102324,
       0xa369c7ad8be54f2102851,
       0x2fedcba98765432102854,
       0x1fedcba98765432104449] (by decide +kernel)
  · exact via ⟨25,25,[0,0,0,72,60,72,24,24,36,24,24,24,30,18,42,78]⟩
      [0x9f6789abcde5432101892,
       0xb369c7ad8be54f2102851,
       0xfedcba98765432102852,
       0x3fedcba98765432102854] (by decide +kernel)
  · exact via ⟨2,2,[0,0,0,6,6,6,3,3,3,0,3,3,0,0,3,6]⟩
      [0x7fedcba98765432102321] (by decide +kernel)
  · exact via ⟨7,7,[0,0,5,19,18,19,8,6,5,5,8,6,11,5,8,18]⟩
      [0x8fedcba98765432102321,
       0xd369c7ad8be54f2102851,
       0x1369c7ad8be54f2102852,
       0xdfedcba98765432104291,
       0x1fedcba98765432104292] (by decide +kernel)
  · exact via ⟨49,49,[0,0,36,126,126,132,54,42,36,36,54,42,78,36,54,132]⟩
      [0x9fedcba98765432102321,
       0xe369c7ad8be54f2102851,
       0x2369c7ad8be54f2102852,
       0xefedcba98765432104291,
       0x2fedcba98765432104292,
       0xfedcba98765432104449,
       0x1fedcba98765432104451] (by decide +kernel)
  · exact via ⟨13,13,[0,6,12,30,30,36,12,12,12,12,18,12,18,12,12,30]⟩
      [0xafedcba98765432102321,
       0xf369c7ad8be54f2102851,
       0x3369c7ad8be54f2102852,
       0xffedcba98765432104291,
       0x3fedcba98765432104292,
       0x1fedcba98765432104449,
       0x2fedcba98765432104451,
       0xfedcba9876543210c441] (by decide +kernel)
  · exact via ⟨25,25,[0,0,6,66,54,66,30,24,36,18,30,30,30,30,24,78]⟩
      [0xef6789abcde5432101892,
       0x10369c7ad8be54f2102851,
       0x4369c7ad8be54f2102852,
       0xffedcba9876543210428c,
       0x10fedcba98765432104291,
       0x4fedcba98765432104292,
       0xfedcba98765432104294,
       0xdfdec786ab954321042a4,
       0x3fedcba98765432104451] (by decide +kernel)
  · exact via ⟨3,3,[0,0,0,9,6,8,3,3,4,3,4,3,4,3,3,9]⟩
      [0xff6789abcde5432101892,
       0x11369c7ad8be54f2102851,
       0x5369c7ad8be54f2102852,
       0xfedcba98765432102854,
       0xef768dcea9b5432102864,
       0x11fedcba98765432104291,
       0x5fedcba98765432104292,
       0x369c7ad8be54f2104294,
       0xefdec786ab954321042a4,
       0x4fedcba98765432104451] (by decide +kernel)
  · exact via ⟨5,5,[0,6,0,12,18,12,6,0,0,6,6,0,12,6,6,12]⟩
      [] (by decide +kernel)
  · exact via ⟨5,5,[0,6,0,12,18,12,0,0,6,6,6,6,6,6,6,12]⟩
      [] (by decide +kernel)
  · exact via ⟨5,5,[0,6,0,12,18,12,0,6,0,6,12,6,6,6,0,12]⟩
      [] (by decide +kernel)
  · exact via ⟨1,1,[1,0,0,1,4,4,0,0,1,0,1,0,2,1,1,4]⟩
      [0xfedcba9876543210188a,
       0x1fedcba9876543210230a,
       0x2fedcba9876543210444a] (by decide +kernel)
  · exact via ⟨1,1,[0,0,0,0,6,6,0,0,0,0,0,0,0,0,0,6]⟩
      [0xfedcba98765432101509,
       0x1fedcba9876543210188a,
       0x2fedcba9876543210230a,
       0x3fedcba9876543210444a] (by decide +kernel)
  · exact via ⟨7,7,[6,0,0,18,24,33,0,0,6,9,6,3,6,9,3,18]⟩
      [] (by decide +kernel)
  · exact via ⟨5,5,[0,6,0,18,21,18,0,0,6,6,3,3,3,6,3,6]⟩
      [0xfedcba98765432109501] (by decide +kernel)
  · exact via ⟨1,1,[0,0,0,4,4,4,2,2,2,0,0,0,0,0,0,2]⟩
      [0x1fedcba98765432109501,
       0xfedcba9876543210a302] (by decide +kernel)
  · exact via ⟨8,8,[0,6,0,21,30,21,6,6,9,6,9,6,9,6,6,21]⟩
      [0x8f6789abcde5432102321,
       0xfedcba98765432102324] (by decide +kernel)
  · exact via ⟨5,5,[0,0,0,12,15,12,6,6,6,3,6,6,6,3,6,18]⟩
      [0xfedcba9876543210230a,
       0x19fedcba98765432102312,
       0x9f6789abcde5432102321,
       0x4fedcba98765432102322,
       0x1fedcba98765432102324] (by decide +kernel)
  · exact via ⟨14,14,[0,15,9,30,39,36,18,9,21,9,12,18,12,9,18,30]⟩
      [0xafedcba987654321018a1,
       0xaf6789abcde5432102321,
       0xfedcba98765432104291] (by decide +kernel)
  · exact via ⟨5,5,[0,6,0,12,14,12,6,6,4,4,6,6,6,4,6,12]⟩
      [0xbf6789abcde5432102321,
       0xfedcba98765432102324] (by decide +kernel)
  · exact via ⟨17,17,[0,18,12,36,48,36,18,12,18,18,18,18,18,18,12,36]⟩
      [0xcf6789abcde5432102321,
       0x2fedcba98765432104291] (by decide +kernel)
  · exact via ⟨11,11,[0,15,9,21,30,27,12,9,9,9,18,12,9,12,9,21]⟩
      [0xdfedcba987654321018a1,
       0xdf6789abcde5432102321,
       0x3fedcba98765432104291] (by decide +kernel)
  · exact via ⟨17,17,[0,18,12,36,48,36,12,12,18,18,24,24,12,18,12,36]⟩
      [0xef6789abcde5432102321,
       0x4fedcba98765432104291] (by decide +kernel)
  · exact via ⟨5,5,[0,0,6,12,12,12,6,6,6,0,6,6,6,6,6,12]⟩
      [0x2fedcba9876543210230a,
       0x1ffedcba98765432102312,
       0xff6789abcde5432102321,
       0x1fedcba98765432102322,
       0x5fedcba98765432104291,
       0x3fedcba98765432104292,
       0xfedcba9876543210a302] (by decide +kernel)
  · exact via ⟨26,26,[0,3,3,75,66,75,27,24,33,9,30,27,27,36,30,75]⟩
      [0x20f6789abcde5432101892,
       0x10fedcba987654321018a1,
       0x20fedcba98765432102312,
       0x10f6789abcde5432102321,
       0x6fedcba98765432104291,
       0x4fedcba98765432104292,
       0xfedcba98765432104294] (by decide +kernel)

theorem merge2432
    (h2368 : Frontier rows2368)
    (h2400 : Frontier rows2400) : Frontier rows2432 := by
  refine extend ?_ links2432
  unfold ext2432
  refine put (fetch h2368 25 rfl) ?_
  refine put (fetch h2368 29 rfl) ?_
  refine put (fetch h2400 2 rfl) ?_
  refine put (fetch h2400 25 rfl) ?_
  refine put (fetch h2400 27 rfl) ?_
  refine put (fetch h2400 30 rfl) ?_
  refine put (fetch h2400 31 rfl) ?_
  exact noItems

end Eight.Table
