module

public import Lemma040.EightTable

@[expose] public section

namespace Eight.Table
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 12000000

def ext2464 : List Pos := [⟨14,[32824,33216,36352,61440,4680,9288,8848,5392,6280]⟩,
  ⟨4,[32824,33216,36352,61440,4680,9352,18696,17488,10336]⟩,
  ⟨4,[32824,33216,36352,61440,4680,9352,18696,17488,6288]⟩,
  ⟨4,[32824,33216,36352,61440,4680,9352,18696,17488]⟩,
  ⟨4,[32824,33216,36352,61440,4680,9352,18696,5396,10340]⟩,
  ⟨4,[32824,33216,36352,61440,4680,9352,18696,5396,17506,8978]⟩,
  ⟨4,[32824,33216,36352,61440,4680,9352,18696,5396,17506,6305]⟩,
  ⟨4,[32824,33216,36352,61440,4680,9352,18696,5396,17506,6306,10321]⟩]

theorem links2464 : Linked ext2464 rows2464 := by
  unfold rows2464
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, True.intro⟩
  · exact via ⟨1,1,[0,1,1,2,2,2,1,1,1,1,2,1,1,1,1,2]⟩
      [0x6fedcba987654321018a1,
       0x6f6789abcde5432102321,
       0x7fedcba98765432102851,
       0x7369c7ad8be54f2104291] (by decide +kernel)
  · exact via ⟨1,1,[0,1,1,2,2,2,1,1,1,1,2,1,1,1,1,2]⟩
      [0x7fedcba987654321018a1,
       0x7f6789abcde5432102321,
       0x8fedcba98765432102851,
       0x8369c7ad8be54f2104291] (by decide +kernel)
  · exact via ⟨6,6,[0,4,4,14,13,12,8,6,8,5,8,6,8,5,8,14]⟩
      [0x8fedcba987654321018a1,
       0x7fedcba98765432102312,
       0x8f6789abcde5432102321,
       0xfedcba98765432102322,
       0x1fedcba98765432102324,
       0x9fedcba98765432102851,
       0x6f768dcea9b5432102864,
       0x9369c7ad8be54f2104291,
       0x6fdec786ab954321042a4] (by decide +kernel)
  · exact via ⟨7,7,[0,0,6,18,24,18,6,6,6,6,12,6,6,6,6,18]⟩
      [0x9fedcba987654321018a1,
       0xfedcba987654321018a2,
       0x9f6789abcde5432102321,
       0xf6789abcde5432102322] (by decide +kernel)
  · exact via ⟨17,17,[6,0,0,48,48,42,18,18,6,18,24,18,24,18,18,48]⟩
      [0xaf6789abcde5432102321,
       0x1f6789abcde5432102322,
       0xfedcba98765432102324] (by decide +kernel)
  · exact via ⟨1,1,[0,0,0,3,3,2,1,1,1,1,2,1,1,1,1,3]⟩
      [0xbfedcba987654321018a1,
       0x2fedcba987654321018a2,
       0xfedcba987654321018a4,
       0xbf6789abcde5432102321,
       0x2f6789abcde5432102322,
       0x3eb8da7c9654f2102324] (by decide +kernel)
  · exact via ⟨17,17,[0,0,6,48,54,54,18,18,18,18,18,6,18,6,12,48]⟩
      [0xcfedcba987654321018a1,
       0x3fedcba987654321018a2,
       0xcf6789abcde5432102321,
       0x3f6789abcde5432102322,
       0xfedcba98765432102851] (by decide +kernel)
  · exact via ⟨43,43,[0,0,30,114,126,102,72,48,48,48,48,30,48,30,36,114]⟩
      [0xfedcba98765432101521,
       0xdfedcba987654321018a1,
       0x4fedcba987654321018a2,
       0xdf6789abcde5432102321,
       0x4f6789abcde5432102322] (by decide +kernel)
  · exact via ⟨25,25,[0,0,0,78,72,60,36,24,42,24,24,18,24,24,30,72]⟩
      [0xefedcba987654321018a1,
       0x5fedcba987654321018a2,
       0xfedcba987654321018a4,
       0xcfdec786ab954321042a4] (by decide +kernel)
  · exact via ⟨1,1,[0,0,0,3,3,2,1,1,1,1,2,1,1,1,1,3]⟩
      [0xffedcba987654321018a1,
       0x6fedcba987654321018a2,
       0x3eb8da7c9654f21018a4,
       0xff6789abcde5432102321,
       0x6f6789abcde5432102322,
       0xfedcba98765432102324,
       0xdfdec786ab954321042a4] (by decide +kernel)
  · exact via ⟨1,1,[0,1,1,2,2,2,1,1,1,1,2,1,1,1,1,2]⟩
      [0x10fedcba987654321018a1,
       0x10f6789abcde5432102321,
       0xf6789abcde5432102851,
       0xfedcba98765432104291] (by decide +kernel)
  · exact via ⟨43,43,[0,24,42,96,84,78,48,42,54,42,66,42,54,42,66,96]⟩
      [0x10f6789abcde5432101892,
       0x11fedcba987654321018a1,
       0x8fedcba987654321018a2,
       0x10fedcba98765432102312,
       0x11f6789abcde5432102321,
       0x8f6789abcde5432102322,
       0x1f6789abcde5432102851,
       0xfedcba98765432102852,
       0x1fedcba98765432104291] (by decide +kernel)
  · exact via ⟨5,5,[0,0,6,12,6,6,6,6,6,6,12,6,6,6,6,12]⟩
      [0x11f6789abcde5432101892,
       0x12fedcba987654321018a1,
       0x9fedcba987654321018a2,
       0x11fedcba98765432102312,
       0x12f6789abcde5432102321,
       0x9f6789abcde5432102322,
       0x2f6789abcde5432102851,
       0xf6789abcde5432102852,
       0x2fedcba98765432104291,
       0xfedcba98765432104292] (by decide +kernel)
  · exact via ⟨5,5,[0,0,6,12,18,12,4,4,6,4,6,4,6,4,4,12]⟩
      [0xf9ba687ced54320118a1,
       0xf9ba687ced54321018a2,
       0xf768dcea9b5432012321,
       0xf768dcea9b5432102322,
       0xf6789abcde5432014461,
       0xf6789abcde5432104462] (by decide +kernel)
  · exact via ⟨13,13,[0,0,6,36,42,30,12,12,12,12,18,12,18,12,12,36]⟩
      [0x1f9ba687ced54320118a1,
       0x1f9ba687ced54321018a2,
       0x1f768dcea9b5432012321,
       0x1f768dcea9b5432102322,
       0xfedcba98765432102324,
       0x12f768dcea9b5432102864,
       0x12fdec786ab954321042a4,
       0x1f6789abcde5432014461,
       0x1f6789abcde5432104462] (by decide +kernel)
  · exact via ⟨1,1,[0,0,0,3,3,2,1,1,1,1,2,1,1,1,1,3]⟩
      [0x2f9ba687ced54320118a1,
       0x2f9ba687ced54321018a2,
       0xfedcba987654321018a4,
       0x2f768dcea9b5432012321,
       0x2f768dcea9b5432102322,
       0xf6789abcde5432102324,
       0x13f768dcea9b5432102864,
       0x13fdec786ab954321042a4] (by decide +kernel)
  · exact via ⟨2,2,[0,0,0,6,6,3,2,2,3,2,3,2,3,2,2,6]⟩
      [0x3f9ba687ced54320118a1,
       0x3f9ba687ced54321018a2,
       0xf9ba687ced54321018a4,
       0x3f768dcea9b5432012321,
       0x3f768dcea9b5432102322,
       0xf768dcea9b5432102324,
       0x14f768dcea9b5432102864,
       0x14fdec786ab954321042a4,
       0x3f6789abcde5432014461,
       0x3f6789abcde5432104462,
       0xf6789abcde5432104464] (by decide +kernel)
  · exact via ⟨5,5,[0,0,0,12,6,6,6,6,6,6,6,6,6,6,6,18]⟩
      [0x14fcde9ab6785432101510,
       0x14fcde9ab6784532101520,
       0x14fdcea9b7685432101890,
       0x14fdcea9b76845321018a0,
       0x14fced9ba6875432102310,
       0x14fced9ba6874532102320,
       0x14fdecab97865432102850,
       0x14fdecab97864532102860,
       0x14fecdb9a8675432104290,
       0x14fecdb9a86745321042a0,
       0x14fedcba98765432104450,
       0x14fedcba98764532104460,
       0xf768dcea9b5431021511,
       0xf768dcea9b5431201512,
       0xf768dcea9b5432101514,
       0xf768dcea9b4531021521,
       0xf768dcea9b4531201522,
       0xf768dcea9b4532101524,
       0xf678cde9ab5431021891,
       0xf678cde9ab5431201892,
       0xf678cde9ab5432101894,
       0xf678cde9ab45310218a1,
       0xf678cde9ab45312018a2,
       0xf678cde9ab45321018a4,
       0xf786decab95431022311,
       0xf786decab95431202312,
       0xf786decab95432102314,
       0xf786decab94531022321,
       0xf786decab94531202322,
       0xf786decab94532102324,
       0xf687ced9ba5431022851,
       0xf687ced9ba5431202852,
       0xf687ced9ba5432102854,
       0xf687ced9ba4531022861,
       0xf687ced9ba4531202862,
       0xf687ced9ba4532102864,
       0xf876edcba95431024291,
       0xf876edcba95431204292,
       0xf876edcba95432104294,
       0xf876edcba945310242a1,
       0xf876edcba945312042a2,
       0xf876edcba945321042a4,
       0xf867ecdb9a5431024451,
       0xf867ecdb9a5431204452,
       0xf867ecdb9a5432104454,
       0xf867ecdb9a4531024461,
       0xf867ecdb9a4531204462,
       0xf867ecdb9a4532104464] (by decide +kernel)
  · exact via ⟨0,4,[0,0,0,1,1,1,2,1,0,1,2,1,1,1,1,1]⟩
      [] (by decide +kernel)
  · exact via ⟨0,11,[1,0,1,3,3,3,3,3,3,1,1,1,4,3,3,4]⟩
      [] (by decide +kernel)
  · exact via ⟨0,25,[2,0,2,6,6,6,7,7,7,2,2,2,10,8,8,9]⟩
      [] (by decide +kernel)
  · exact via ⟨0,30,[3,1,4,7,8,7,8,8,7,4,6,4,9,7,8,10]⟩
      [0x1fedcba98765432102311,
       0xfedcba98765432102861,
       0x1f9badce8765342104909] (by decide +kernel)
  · exact via ⟨0,20,[2,2,2,5,5,5,5,5,5,4,4,4,4,4,4,6]⟩
      [0xfedcba98765432109405,
       0xfedcba98765432019406] (by decide +kernel)
  · exact via ⟨0,11,[1,1,1,3,3,2,3,3,2,2,2,2,4,2,2,3]⟩
      [0x4fedcba98765432101460,
       0x4fdec9ab86753421014a0,
       0x4fdecba95438762101508,
       0x4fedc9ab5348672101510,
       0x18f876534cde9ba2101520,
       0x17fb9a876543ecd2102250,
       0x17f867ba9534ecd2102290,
       0x19f9badce8765342102310,
       0x17f8679abedc5432102848,
       0x17fb9a678edc5342102850,
       0x19fdecba95438762102860,
       0x17f9ba876ecd5432104288,
       0x17f687ba9ecd5342104290,
       0x19fb9adce53487621042a0,
       0x17f6879ab543edc2104848,
       0x17f9ba678534edc2104888,
       0x19fedcba98765432104908,
       0xfdecba95438761022311,
       0xfdecba95438761202312,
       0xfdecba95438762102314,
       0xfdec9ab8675341022861,
       0xfdec9ab8675341202862,
       0xfdec9ab8675342102864,
       0xfedcba987654310242a1,
       0xfedcba987654312042a2,
       0xfedcba987654321042a4,
       0xfedc9ab5348671024909,
       0xfedc9ab534867120490a,
       0xfedc9ab534867210490c] (by decide +kernel)
  · exact via ⟨3,3,[0,0,0,4,6,4,6,6,8,6,4,4,2,4,2,8]⟩
      [] (by decide +kernel)
  · exact via ⟨1,1,[0,0,0,0,0,0,2,2,2,2,2,2,2,2,2,2]⟩
      [] (by decide +kernel)
  · exact via ⟨1,1,[0,0,0,0,6,0,0,0,6,6,0,0,0,6,0,0]⟩
      [] (by decide +kernel)
  · exact via ⟨17,17,[0,12,12,12,36,12,18,30,42,30,30,18,18,42,18,30]⟩
      [0x2fedcba98765432102861,
       0x1fedcba987654321042a1,
       0xfedcba98765432104909] (by decide +kernel)
  · exact via ⟨5,5,[0,6,6,6,6,6,8,6,8,6,8,4,8,8,6,8]⟩
      [0xfedcba98765432101891] (by decide +kernel)
  · exact via ⟨31,31,[0,12,12,30,24,24,36,54,48,48,54,48,48,66,60,72]⟩
      [] (by decide +kernel)
  · exact via ⟨11,11,[0,8,8,14,12,8,12,14,16,16,18,16,16,22,20,24]⟩
      [0xfedcba987654321042a1] (by decide +kernel)
  · exact via ⟨5,5,[0,6,6,6,12,6,6,0,6,12,6,6,6,12,6,6]⟩
      [] (by decide +kernel)

theorem merge2464
    (h2336 : Frontier rows2336)
    (h2368 : Frontier rows2368)
    (h2432 : Frontier rows2432) : Frontier rows2464 := by
  refine extend ?_ links2464
  unfold ext2464
  refine put (fetch h2336 31 rfl) ?_
  refine put (fetch h2368 9 rfl) ?_
  refine put (fetch h2368 12 rfl) ?_
  refine put (fetch h2368 13 rfl) ?_
  refine put (fetch h2368 25 rfl) ?_
  refine put (fetch h2368 29 rfl) ?_
  refine put (fetch h2432 14 rfl) ?_
  refine put (fetch h2432 31 rfl) ?_
  exact noItems

end Eight.Table
