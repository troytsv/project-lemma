module

public import Lemma040.EightTable

@[expose] public section

namespace Eight.Table
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 12000000

def ext2368 : List Pos := [⟨14,[33184,33216,36352,61440,4737,9346,17154,10497,8800]⟩,
  ⟨14,[35104,33216,36352,61440,4865,8800,10369,9474]⟩,
  ⟨14,[32824,33216,36352,61440,4680,9288,17032,5264]⟩,
  ⟨14,[32824,33216,36352,61440,4680,9288,17032,8848]⟩,
  ⟨4,[32824,33216,36352,61440,4680,9288,17032]⟩,
  ⟨14,[32824,33216,36352,61440,4680,9288,18568,5264]⟩,
  ⟨14,[32824,33216,36352,61440,4680,9288,18568,18512]⟩,
  ⟨4,[32824,33216,36352,61440,4680,9288,18568]⟩,
  ⟨14,[15,113,897,7169,1170,1188,1224]⟩,
  ⟨14,[15,113,897,7169,1170,1188,1300]⟩,
  ⟨14,[32824,33216,36352,61440,4680,9288,8848,5200]⟩,
  ⟨14,[32824,33216,36352,61440,4680,9288,8848,5264]⟩,
  ⟨14,[32824,33216,36352,61440,4680,9288,8848,5392,5280]⟩,
  ⟨14,[32824,33216,36352,61440,4680,9288,8848,5392,6224]⟩,
  ⟨14,[32824,33216,36352,61440,4680,9288,8848,5392,6280]⟩]

theorem links2368 : Linked ext2368 rows2368 := by
  unfold rows2368
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, True.intro⟩
  · exact via ⟨0,4,[0,0,0,2,1,0,2,1,1,1,1,1,1,1,1,1]⟩
      [] (by decide +kernel)
  · exact via ⟨0,8,[0,0,0,2,4,0,2,2,2,3,3,1,3,3,1,2]⟩
      [0xdfedcba987654321014a0,
       0xefedcba98765432101850,
       0xffedcba98765432101888,
       0xdfecdb9a7865432102320,
       0xefecdb9a7865432102850,
       0xffecdb9a7865432102908,
       0xefba9edc7865432104250,
       0xffba9edc7865432104308,
       0xefb9aecd8765432104450,
       0xffb9aecd8765432104488,
       0xfedcba98765432104850] (by decide +kernel)
  · exact via ⟨0,4,[0,0,0,2,2,2,0,2,0,2,0,0,0,2,0,2]⟩
      [] (by decide +kernel)
  · exact via ⟨7,7,[0,0,0,15,15,3,15,15,3,18,12,6,12,18,6,12]⟩
      [0xdfedcba98765432101450,
       0xdfedcba95438762101488,
       0xefedcba98765432101490,
       0x1fedcba954387621014a0,
       0x1fedcba98765432101510,
       0x5fba9edc5438762101850,
       0x5fba9edc8765432101888,
       0xfedcba987654321022a0,
       0xfedcba95438762102310,
       0x9f867543dcea9b2102320,
       0x6fb9aecd5438762102850,
       0x4d18a659ecf70b4322860,
       0x6fb9aecd8765432102888,
       0x4d18a65970becf4322908,
       0x6fedcba95438762104250,
       0x4d6951a8ecf70b4324260,
       0x6fedcba98765432104288,
       0x4d6951a870becf4324308,
       0x5fecdb9a5438762104450,
       0x5fecdb9a8765432104488,
       0x8fba9edc5438762104850,
       0x8fba9edc8765432104888] (by decide +kernel)
  · exact via ⟨0,5,[1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]⟩
      [0xcfedcba987654321004c8,
       0xdfedcba98765432100514,
       0x8210543ba9876decf0518,
       0xdfedcba98764531200522,
       0x8210543ba9867dcef0528,
       0x8210543ba9dec876f0542,
       0x8210543ba9dce867f0544,
       0xb210543876edcba9f0548,
       0xdfedcba89765432100614,
       0x8210543ab9876decf0618,
       0xdfedcba89764531200622,
       0x8210543ab9867dcef0628,
       0x8210543ab9dec876f0642,
       0x8210543ab9dce867f0644,
       0xb210543786edcba9f0648,
       0xdfed987cba65432100894,
       0x8210ba9543876decf0898,
       0xdfed987cba645312008a2,
       0x8210ba9543867dcef08a8,
       0x8210ba9543dec876f08c2,
       0x8210ba9543dce867f08c4,
       0xb210876543edcba9f08c8,
       0x210876543ba9edcf0914,
       0x210876543edcba9f0922,
       0x210876453ba9edcf0a14,
       0x210876453edcba9f0a22,
       0xdfed897cba65432101094,
       0x8210ab9543876decf1098,
       0xdfed897cba645312010a2,
       0x8210ab9543867dcef10a8,
       0x8210ab9543dec876f10c2,
       0x8210ab9543dce867f10c4,
       0xb210786543edcba9f10c8,
       0x210786543ba9edcf1114,
       0x210786543edcba9f1122,
       0x210786453ba9edcf1214,
       0x210786453edcba9f1222] (by decide +kernel)
  · exact via ⟨0,6,[0,0,0,1,1,1,1,1,1,1,1,1,1,1,1,1]⟩
      [] (by decide +kernel)
  · exact via ⟨0,5,[0,0,0,1,0,1,1,1,1,1,1,1,1,3,1,1]⟩
      [0xfedcba98765432102310] (by decide +kernel)
  · exact via ⟨0,4,[0,0,0,1,2,1,1,0,0,1,1,1,1,1,1,1]⟩
      [0xfedcba98765432101890,
       0xfced9ba6875432102310] (by decide +kernel)
  · exact via ⟨0,4,[0,0,0,1,1,1,1,1,1,1,1,1,1,1,1,1]⟩
      [0xfdce534b9a8762101890,
       0xfdecba95438762102310,
       0xfedcba987654321042a0] (by decide +kernel)
  · exact via ⟨0,5,[0,0,0,1,1,1,2,2,2,1,1,1,1,1,1,2]⟩
      [0xfedcba98765432101520,
       0xfdecab97864532101890,
       0xfba9edc8764532102310,
       0xfab9dec78654321042a0] (by decide +kernel)
  · exact via ⟨0,5,[0,0,0,1,3,1,1,1,2,0,3,1,3,0,1,1]⟩
      [] (by decide +kernel)
  · exact via ⟨0,3,[0,0,0,1,1,1,0,0,0,1,1,1,1,1,1,1]⟩
      [0x3fcde9ab6784532101520,
       0x3fdecab97864532102860,
       0x3fecdb9a86745321042a0] (by decide +kernel)
  · exact via ⟨0,9,[0,0,0,3,3,3,2,2,2,2,2,2,2,2,2,3]⟩
      [0x1fedcba98765432101510,
       0x3fb9a867ecd4532101520,
       0xfedcba98765432102310,
       0x1f687ced9ba5432102850,
       0x3fdecab97864532102860,
       0x1fa9b768dce5432104290,
       0x3f678cde9ab45321042a0] (by decide +kernel)
  · exact via ⟨0,5,[0,0,0,2,2,2,1,1,1,1,1,1,1,1,1,2]⟩
      [0xcfced867ab95342101510,
       0x3fecd867b9a5432101520,
       0xfedcba98765432101890,
       0xfab9dec7865432102310,
       0xcfcdea9b8765342102850,
       0x3fedcba98765432102860,
       0xcf687ecdba95342104290,
       0x3f687ced9ba54321042a0,
       0xd981e07cbaf65d4324460] (by decide +kernel)
  · exact via ⟨11,11,[12,0,18,18,24,30,18,12,6,6,12,12,12,12,12,18]⟩
      [] (by decide +kernel)
  · exact via ⟨19,19,[12,0,30,24,24,36,30,24,18,18,18,30,24,30,18,48]⟩
      [] (by decide +kernel)
  · exact via ⟨13,13,[0,0,18,36,24,36,18,12,12,12,12,18,12,18,12,24]⟩
      [0x1fedcba98765432101891,
       0xfedcba98765432109881] (by decide +kernel)
  · exact via ⟨5,5,[0,0,6,12,12,18,6,0,0,6,6,6,6,6,6,12]⟩
      [0xfedcba98765432101889,
       0x2fedcba98765432101891,
       0x1fedcba98765432109881] (by decide +kernel)
  · exact via ⟨1,1,[1,0,1,2,2,2,2,1,1,1,1,1,1,1,1,2]⟩
      [0xfedcba987654321018a2,
       0x3eb8da7c9654f2102322] (by decide +kernel)
  · exact via ⟨2,2,[0,0,0,6,6,6,3,0,3,0,0,3,3,3,3,6]⟩
      [0xfedcba98765432104294] (by decide +kernel)
  · exact via ⟨1,1,[1,0,1,2,2,2,1,1,1,1,2,1,1,1,1,2]⟩
      [0xfedcba98765432102852] (by decide +kernel)
  · exact via ⟨2,2,[0,0,0,6,6,6,3,3,0,0,3,0,3,3,3,6]⟩
      [0xfedcba98765432102311] (by decide +kernel)
  · exact via ⟨5,5,[3,0,3,12,9,12,6,3,3,6,6,6,9,6,6,12]⟩
      [0x1fedcba98765432102311,
       0x2fedcba98765432102852,
       0x3fedcba98765432104294,
       0xfedcba98765432104452] (by decide +kernel)
  · exact via ⟨13,13,[0,0,6,36,24,36,18,0,6,18,18,18,24,18,18,36]⟩
      [0xfedcba98765432101891,
       0x3eb8da7c9654f2102311,
       0x4fedcba98765432104294] (by decide +kernel)
  · exact via ⟨11,11,[0,0,18,24,24,12,12,12,18,12,18,12,18,12,12,24]⟩
      [0xf9ba687ced54321018a1,
       0xf9ba687ced54320118a2,
       0xf768dcea9b5432102321,
       0xf768dcea9b5432012322,
       0xfedcba98765432104461,
       0xfedcba98765432014462] (by decide +kernel)
  · exact via ⟨3,3,[0,0,2,8,8,6,2,2,4,2,4,4,4,4,4,8]⟩
      [0x1f9ba687ced54321018a1,
       0x1f9ba687ced54320118a2,
       0x1f768dcea9b5432102321,
       0x1f768dcea9b5432012322,
       0xf768dcea9b54321042a4,
       0x1fedcba98765432104461,
       0x1fedcba98765432014462] (by decide +kernel)
  · exact via ⟨23,23,[12,30,0,48,60,48,18,18,30,30,24,18,24,30,18,48]⟩
      [0xf768dcea9b5432102864] (by decide +kernel)
  · exact via ⟨11,11,[0,18,0,24,24,12,12,12,18,18,12,12,12,18,12,24]⟩
      [0xfedcba98765432101521,
       0x1f768dcea9b5432102864] (by decide +kernel)
  · exact via ⟨1,1,[0,1,1,2,2,2,1,1,2,1,1,1,1,1,1,2]⟩
      [0xfedcba98765432102851,
       0x369c7ad8be54f2104291] (by decide +kernel)
  · exact via ⟨13,13,[0,6,0,36,36,24,6,0,18,18,18,18,18,18,24,36]⟩
      [0xfedcba987654321018a2,
       0x3f768dcea9b5432102864,
       0x3fdec786ab954321042a4] (by decide +kernel)
  · exact via ⟨7,7,[0,4,10,10,10,14,4,10,2,12,10,8,10,10,10,18]⟩
      [] (by decide +kernel)
  · exact via ⟨25,25,[12,0,30,54,54,66,24,30,6,36,30,12,30,30,30,54]⟩
      [0xfedcba98765432109882] (by decide +kernel)

theorem merge2368
    (h0736 : Frontier rows0736)
    (h1408 : Frontier rows1408)
    (h1440 : Frontier rows1440)
    (h1888 : Frontier rows1888)
    (h2336 : Frontier rows2336) : Frontier rows2368 := by
  refine extend ?_ links2368
  unfold ext2368
  refine put (fetch h0736 3 rfl) ?_
  refine put (fetch h1408 24 rfl) ?_
  refine put (fetch h1440 6 rfl) ?_
  refine put (fetch h1440 7 rfl) ?_
  refine put (fetch h1440 12 rfl) ?_
  refine put (fetch h1888 0 rfl) ?_
  refine put (fetch h1888 1 rfl) ?_
  refine put (fetch h1888 2 rfl) ?_
  refine put (fetch h2336 25 rfl) ?_
  refine put (fetch h2336 26 rfl) ?_
  refine put (fetch h2336 27 rfl) ?_
  refine put (fetch h2336 28 rfl) ?_
  refine put (fetch h2336 29 rfl) ?_
  refine put (fetch h2336 30 rfl) ?_
  refine put (fetch h2336 31 rfl) ?_
  exact noItems

end Eight.Table
