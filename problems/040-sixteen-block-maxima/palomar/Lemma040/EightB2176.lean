module

public import Lemma040.EightTable

@[expose] public section

namespace Eight.Table
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 12000000

def ext2176 : List Pos := [⟨3,[33216,36352,61440,4673,9282,17026,6402,32783,18516,10373]⟩,
  ⟨3,[33216,36352,61440,4673,9282,17026,6402,32783,18516,8984]⟩,
  ⟨3,[33216,36352,61440,4673,9282,17026,6402,32783,18516,17673]⟩,
  ⟨3,[33216,36352,61440,4673,9282,17026,6402,32783,18516,17681]⟩,
  ⟨3,[33216,36352,61440,4673,9282,17026,6402,32783,18516,17697,5260]⟩]

theorem links2176 : Linked ext2176 rows2176 := by
  unfold rows2176
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, True.intro⟩
  · exact via ⟨9,9,[14,12,16,0,4,12,14,4,12,14,16,12,14,12,12,12]⟩
      [0x4fedcba9876543210148c,
       0x1fedcba98765432102318,
       0x2fba9edc7865432102889,
       0x3fba9edc7865432102891] (by decide +kernel)
  · exact via ⟨85,85,[186,108,108,0,108,24,162,108,60,162,120,120,162,72,120,108]⟩
      [0x5fedcba9876543210148c,
       0x2fba9edc7865432101498,
       0x51e79b8cad65432f0230c,
       0x2fedcba98765432102318,
       0xfedcba98765432102324,
       0x3fba9edc7865432102889,
       0x3fedcba98765432104509] (by decide +kernel)
  · exact via ⟨3,3,[6,4,4,0,4,0,6,4,4,6,4,4,6,0,4,4]⟩
      [0x61e79b8cad65432f0230c,
       0x3fedcba98765432102318,
       0x1fedcba98765432102324,
       0x4fba9edc7865432102889,
       0xfedcba987654321028a1] (by decide +kernel)
  · exact via ⟨2,2,[3,3,3,0,0,3,3,3,3,3,3,3,3,0,3,3]⟩
      [0x4fba9edc7865432101498,
       0x71e79b8cad65432f0230c,
       0x1e79b8cad65432f02314,
       0x5fba9edc7865432102889,
       0x6fba9edc7865432102891] (by decide +kernel)
  · exact via ⟨2,2,[3,3,0,0,0,0,6,3,3,3,3,3,3,3,3,6]⟩
      [0x8fedcba9876543210148c,
       0x1fedcba98765432101494,
       0x5fba9edc7865432101498,
       0xfedcba987654321014a4,
       0x81e79b8cad65432f0230c,
       0x11e79b8cad65432f02314,
       0x5fedcba98765432102318,
       0x1e79b8cad65432f02324] (by decide +kernel)
  · exact via ⟨13,13,[18,21,18,0,12,12,24,12,15,18,12,21,24,15,21,21]⟩
      [0x6fba9edc7865432101498,
       0x7fba9edc7865432102889,
       0x7fedcba98765432104509] (by decide +kernel)
  · exact via ⟨25,25,[36,42,30,0,30,0,66,18,30,42,30,48,42,18,36,42]⟩
      [0x7fba9edc7865432101498,
       0xfedcba987654321014a4,
       0x7fedcba98765432102318,
       0xfba9edc7865432102324,
       0x8fba9edc7865432102889,
       0x1fba9edc78654321028a1,
       0x8fedcba98765432104509,
       0x1fedcba98765432104521] (by decide +kernel)
  · exact via ⟨43,43,[30,60,48,24,0,24,78,48,60,78,60,72,78,48,60,96]⟩
      [0x8fedcba98765432102318,
       0x7fedcba98765432102885,
       0x9fba9edc7865432102889,
       0xafba9edc7865432102891,
       0x2fba9edc78654321028a1,
       0x9fedcba98765432104509,
       0xafedcba98765432104511,
       0x2fedcba98765432104521,
       0xfedcba98765432108033] (by decide +kernel)
  · exact via ⟨5,5,[6,6,6,0,0,0,12,6,6,12,6,6,12,6,6,12]⟩
      [0x9fedcba98765432102318,
       0xafba9edc7865432102889,
       0xbfba9edc7865432102891,
       0x3fba9edc78654321028a1,
       0xafedcba98765432104509,
       0xbfedcba98765432104511,
       0x3fedcba98765432104521,
       0xfedcba98765432104868,
       0x1fedcba98765432108033] (by decide +kernel)
  · exact via ⟨3,3,[4,4,4,2,2,0,6,3,3,6,3,5,6,3,5,6]⟩
      [0xafba9edc7865432101498,
       0xfba9edc78654321014a4,
       0xafedcba98765432102318,
       0xfedcba98765432102324,
       0xbfba9edc7865432102889,
       0xcfba9edc7865432102891,
       0x4fba9edc78654321028a1,
       0xbfedcba98765432104509,
       0xcfedcba98765432104511,
       0x4fedcba98765432104521,
       0x2fedcba98765432108033] (by decide +kernel)
  · exact via ⟨11,11,[30,24,12,12,0,0,18,12,12,18,12,12,18,12,12,24]⟩
      [0xf876decab95432101494,
       0xf876decab95423101498,
       0xf876decab945321014a4,
       0xf876decab945231014a8,
       0xfdec876ba95432102314,
       0xfdec876ba95423102318,
       0xfdec876ba94532102324,
       0xfdec876ba94523102328,
       0xfedcba98765432104854,
       0xfedcba98765423104858,
       0xfedcba98764532104864,
       0xfedcba98764523104868] (by decide +kernel)
  · exact via ⟨1,1,[0,3,0,0,0,0,0,0,0,6,0,3,6,0,3,3]⟩
      [] (by decide +kernel)
  · exact via ⟨3,3,[2,4,4,4,0,4,6,4,4,2,4,4,6,4,4,4]⟩
      [0x1fedcba98765342108017,
       0xfedcba98765432108216] (by decide +kernel)
  · exact via ⟨2,2,[3,3,0,0,0,3,3,3,3,3,3,3,6,3,3,3]⟩
      [0x2fedcba98765342108017] (by decide +kernel)
  · exact via ⟨113,113,[123,180,48,78,0,192,192,195,135,168,195,147,240,135,147,180]⟩
      [0xfedcba98765432102330,
       0x1fedcba9876543210484c,
       0x3fedcba98765342108017,
       0x3fedcba98763254108033] (by decide +kernel)
  · exact via ⟨2,2,[0,3,0,0,0,3,3,3,3,3,3,3,6,3,3,6]⟩
      [0xfedcba98765432102889,
       0x1b8ce79da65432f04509,
       0x2fedcba9876543210484c,
       0x4fedcba98765342108017] (by decide +kernel)
  · exact via ⟨1,1,[0,2,2,2,0,0,2,0,2,0,0,2,4,2,2,2]⟩
      [] (by decide +kernel)
  · exact via ⟨5,5,[0,4,0,4,2,2,2,4,0,12,12,8,12,16,16,8]⟩
      [0x6fedcba98765342108017,
       0xfedcba9876543210804e] (by decide +kernel)
  · exact via ⟨23,23,[24,28,0,24,18,6,34,24,20,34,50,42,46,42,38,34]⟩
      [0xfedcba98765432102324,
       0x7fedcba98765342108017,
       0x7fedcba9876532410801b,
       0x1fedcba9876543210804e] (by decide +kernel)
  · exact via ⟨3,3,[0,4,0,0,4,4,6,4,4,6,4,6,6,4,6,4]⟩
      [0xfedcba98765432102889,
       0x1b8ce79da65432f04509,
       0x8fedcba98765342108017,
       0x8fedcba9876532410801b,
       0x2fedcba9876543210804e] (by decide +kernel)
  · exact via ⟨4,4,[3,6,0,6,3,6,6,3,6,6,3,6,9,6,6,6]⟩
      [0xfedcba98765432101494,
       0x9fedcba98765342108017] (by decide +kernel)
  · exact via ⟨1,1,[0,2,0,2,0,0,2,0,2,2,0,2,4,2,2,2]⟩
      [0x1fedcba98765432101494,
       0x1b8ce79da65432f028a1,
       0xfedcba98765432104521,
       0xafedcba98765342108017] (by decide +kernel)
  · exact via ⟨9,9,[4,14,0,12,8,12,14,12,12,6,12,14,22,12,14,14]⟩
      [0xfedcba98765432102318,
       0xbfedcba98765342108017,
       0xbfedcba9876532410801b] (by decide +kernel)
  · exact via ⟨7,7,[0,12,0,12,6,0,12,6,6,12,12,12,18,12,12,12]⟩
      [0x7fedcba987654321014a4,
       0x1b8ce79da65432f028a1,
       0xfedcba98765432104521,
       0xcfedcba98765342108017,
       0xcfedcba9876352410802b] (by decide +kernel)
  · exact via ⟨1,1,[0,2,0,0,0,0,2,0,0,4,2,2,4,2,2,2]⟩
      [] (by decide +kernel)
  · exact via ⟨3,3,[0,4,4,4,0,0,6,4,4,6,4,6,6,4,6,4]⟩
      [0xefedcba98765342108017,
       0xefedcba98763542108027,
       0xfedcba98765432108072] (by decide +kernel)
  · exact via ⟨4,4,[0,9,0,9,0,3,6,0,6,9,3,9,9,6,6,9]⟩
      [0xfedcba98765432101494,
       0xffedcba98765342108017,
       0xffedcba98763542108027] (by decide +kernel)
  · exact via ⟨59,59,[30,84,60,60,0,60,96,108,90,84,72,96,114,60,102,84]⟩
      [0x5fedcba98765432102318,
       0x10fedcba98765342108017,
       0x10fedcba98763542108027,
       0x10fedcba9876352410802b,
       0xfedcba9876543210821a] (by decide +kernel)
  · exact via ⟨7,7,[0,12,6,0,0,12,12,6,6,12,12,12,18,12,12,12]⟩
      [0x6fedcba98765432102318,
       0x1b8ce79da65432f02889,
       0xfedcba98765432104509,
       0x11fedcba98765342108017,
       0x11fedcba9876352410802b,
       0x1fedcba9876543210821a] (by decide +kernel)
  · exact via ⟨11,11,[15,18,0,12,0,12,15,3,9,24,12,27,27,9,18,24]⟩
      [0x5fedcba98765432101498,
       0xdfedcba987654321014a4,
       0x7fedcba98765432102318,
       0xfedcba98765432102324] (by decide +kernel)
  · exact via ⟨1,1,[1,1,0,0,0,0,2,2,1,2,2,2,2,1,2,3]⟩
      [0x8fedcba98765432102318,
       0x1fedcba98765432102324,
       0xfedcba98765432102328,
       0x13fedcba98765342108017,
       0x13fedcba9876532410801b,
       0x13fedcba98763542108027,
       0x13fedcba9876352410802b] (by decide +kernel)
  · exact via ⟨22,22,[15,24,0,18,24,18,51,27,51,30,48,39,33,33,0,39]⟩
      [0xfedcba9876543210484c,
       0x14fedcba98765342108017,
       0x14fedcba98763254108033] (by decide +kernel)

theorem merge2176
    (h2016 : Frontier rows2016)
    (h2080 : Frontier rows2080)
    (h2112 : Frontier rows2112)
    (h2144 : Frontier rows2144) : Frontier rows2176 := by
  refine extend ?_ links2176
  unfold ext2176
  refine put (fetch h2016 0 rfl) ?_
  refine put (fetch h2080 27 rfl) ?_
  refine put (fetch h2112 28 rfl) ?_
  refine put (fetch h2144 19 rfl) ?_
  refine put (fetch h2144 31 rfl) ?_
  exact noItems

end Eight.Table
