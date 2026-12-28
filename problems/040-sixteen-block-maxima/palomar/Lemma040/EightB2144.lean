module

public import Lemma040.EightTable

@[expose] public section

namespace Eight.Table
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 12000000

def ext2144 : List Pos := [⟨3,[33216,36352,61440,4673,9282,17026,6402,32783,18516,10373]⟩,
  ⟨3,[33216,36352,61440,4673,9282,17026,6402,32783,18516,8984]⟩,
  ⟨3,[33216,36352,61440,4673,9282,17026,6402,32783,18516,17673]⟩,
  ⟨3,[33216,36352,61440,4673,9282,17026,6402,32783,18516,17681,8972,10385,18536,5284]⟩,
  ⟨3,[33216,36352,61440,4673,9282,17026,6402,32783,18516,17681,8972,10385,18536,36890]⟩]

theorem links2144 : Linked ext2144 rows2144 := by
  unfold rows2144
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, True.intro⟩
  · exact via ⟨19,19,[33,24,24,21,3,0,36,30,18,54,39,33,0,18,24,33]⟩
      [0x1fba9edc7865432101498,
       0x3fedcba987654321014a4,
       0x4fedcba9876543210901a] (by decide +kernel)
  · exact via ⟨7,7,[12,3,9,0,0,0,9,9,0,21,15,9,9,12,15,18]⟩
      [0x2fba9edc7865432101498,
       0xfedcba98765432104868] (by decide +kernel)
  · exact via ⟨13,13,[21,12,18,9,9,0,18,18,9,30,24,18,9,21,24,27]⟩
      [0x3fba9edc7865432101498,
       0xfedcba987654321014a4,
       0x1fedcba98765432104868] (by decide +kernel)
  · exact via ⟨25,25,[30,30,42,6,30,0,36,36,48,42,36,36,36,18,36,48]⟩
      [0x4fba9edc7865432101498,
       0x5fba9edc7865432102889,
       0xfedcba987654321028a1,
       0x2fedcba98765432104868] (by decide +kernel)
  · exact via ⟨4,4,[5,4,6,2,4,0,6,4,6,7,7,6,5,5,6,9]⟩
      [0x5fba9edc7865432101498,
       0xfedcba987654321014a4,
       0x6fba9edc7865432102889,
       0x1fedcba987654321028a1,
       0x3fedcba98765432104868] (by decide +kernel)
  · exact via ⟨17,17,[24,18,36,36,0,0,0,42,12,18,0,0,24,36,66,24]⟩
      [] (by decide +kernel)
  · exact via ⟨2,2,[6,0,9,0,6,0,0,0,0,6,3,0,0,6,3,0]⟩
      [] (by decide +kernel)
  · exact via ⟨55,55,[120,48,90,18,72,0,72,72,18,138,96,72,72,66,96,72]⟩
      [0x8fedcba98765432102318,
       0xfedcba98765432102324] (by decide +kernel)
  · exact via ⟨5,5,[2,10,8,0,0,0,8,10,2,10,12,8,0,10,14,10]⟩
      [0x9fba9edc7865432101498] (by decide +kernel)
  · exact via ⟨47,47,[66,72,48,36,0,0,78,72,66,102,60,78,36,66,90,108]⟩
      [0x3fedcba9876543210148c,
       0x1fedcba98765432101494,
       0xafba9edc7865432101498,
       0xfedcba987654321014a4,
       0xafedcba98765432102318] (by decide +kernel)
  · exact via ⟨2,2,[3,3,3,0,3,0,3,0,3,3,3,3,3,3,3,3]⟩
      [0xbfba9edc7865432101498,
       0xcfba9edc7865432102889,
       0xfedcba987654321028a1] (by decide +kernel)
  · exact via ⟨53,53,[78,78,66,66,66,0,66,66,78,78,60,84,60,30,102,96]⟩
      [0x1fedcba987654321028a1] (by decide +kernel)
  · exact via ⟨2,2,[3,3,3,0,3,0,3,0,3,3,3,3,3,3,3,3]⟩
      [0xdfba9edc7865432101498,
       0xefba9edc7865432102889,
       0x2fedcba987654321028a1] (by decide +kernel)
  · exact via ⟨5,5,[3,10,7,0,0,0,10,5,8,10,8,9,10,5,11,10]⟩
      [0xefba9edc7865432101498,
       0x2fedcba98765432102311,
       0xefedcba98765432102318,
       0xdfedcba98765432102885,
       0xffba9edc7865432102889,
       0x8fedcba98765432102891,
       0x3fedcba987654321028a1,
       0x1fedcba9876543210801b,
       0xfedcba9876543210a013] (by decide +kernel)
  · exact via ⟨10,10,[12,15,18,0,9,9,15,12,9,12,9,15,12,12,21,15]⟩
      [0x1e79b8cad65432f0148c,
       0xfedcba9876543210230c,
       0x10fba9edc7865432102889,
       0x10fedcba98765432104509] (by decide +kernel)
  · exact via ⟨3,3,[5,4,5,0,3,2,5,3,3,5,3,4,5,3,7,4]⟩
      [0x11e79b8cad65432f0148c,
       0x1fedcba9876543210230c,
       0x11fba9edc7865432102889,
       0xfedcba987654321028a1] (by decide +kernel)
  · exact via ⟨22,22,[30,30,42,0,27,15,39,33,18,30,30,39,30,15,39,30]⟩
      [0x11fba9edc7865432101498,
       0x2fedcba9876543210230c,
       0xfedcba98765432102324,
       0x12fba9edc7865432102889,
       0x12fedcba98765432104509] (by decide +kernel)
  · exact via ⟨19,19,[24,30,30,0,24,6,36,24,24,30,24,36,30,6,36,30]⟩
      [0x31e79b8cad65432f0148c,
       0x12fba9edc7865432101498,
       0x3fedcba9876543210230c,
       0x1fedcba98765432102324,
       0x13fba9edc7865432102889,
       0xfedcba987654321028a1,
       0x13fedcba98765432104509] (by decide +kernel)
  · exact via ⟨2,2,[4,3,2,0,3,0,3,1,3,3,3,4,3,3,3,3]⟩
      [0x41e79b8cad65432f0148c,
       0x13fba9edc7865432101498,
       0xfedcba987654321014a4,
       0x4fedcba9876543210230c,
       0x1e79b8cad65432f02324] (by decide +kernel)
  · exact via ⟨2,2,[3,3,0,0,0,0,6,3,3,3,3,3,3,3,3,6]⟩
      [0x51e79b8cad65432f0148c,
       0x1e79b8cad65432f01494,
       0x14fba9edc7865432101498,
       0x1fedcba987654321014a4,
       0x5fedcba9876543210230c,
       0xfedcba98765432102314,
       0x14fedcba98765432102318,
       0x11e79b8cad65432f02324] (by decide +kernel)
  · exact via ⟨2,2,[3,3,3,3,0,3,3,0,0,3,3,3,3,3,3,3]⟩
      [0x15fedcba98765432102318] (by decide +kernel)
  · exact via ⟨16,16,[30,33,33,0,0,9,21,12,6,45,30,21,21,24,21,33]⟩
      [0x16fedcba98765432102318,
       0xfedcba98765432104868] (by decide +kernel)
  · exact via ⟨1,1,[6,0,6,0,0,0,0,0,0,0,0,0,6,0,0,0]⟩
      [] (by decide +kernel)
  · exact via ⟨4,4,[8,2,7,0,0,2,6,2,6,6,2,6,13,6,6,7]⟩
      [0x18fedcba98765432102318,
       0x19fba9edc7865432102889,
       0x3fba9edc7865432102891,
       0x19fedcba98765432104509,
       0x3fedcba98765432104511] (by decide +kernel)
  · exact via ⟨41,41,[90,54,54,24,24,0,84,24,66,24,30,54,114,78,60,54]⟩
      [0x19fba9edc7865432101498,
       0x1fedcba987654321014a4,
       0x19fedcba98765432102318,
       0xfedcba98765432102324,
       0x2fedcba98765432108226] (by decide +kernel)
  · exact via ⟨2,2,[2,2,4,1,0,2,3,2,3,2,2,3,4,3,3,4]⟩
      [0x1afedcba98765432102318,
       0x1bfba9edc7865432102889,
       0x5fba9edc7865432102891,
       0x1bfedcba98765432104509,
       0x5fedcba98765432104511] (by decide +kernel)
  · exact via ⟨37,37,[63,57,54,54,0,12,54,39,48,12,39,54,90,54,60,63]⟩
      [0x1fedcba98765432102314,
       0x1bfedcba98765432102318,
       0x6fba9edc7865432102891,
       0x6fedcba98765432104511] (by decide +kernel)
  · exact via ⟨22,22,[36,33,33,24,0,9,33,24,30,15,24,33,51,30,33,39]⟩
      [0x1cfba9edc7865432101498,
       0x2fedcba98765432102314,
       0x1cfedcba98765432102318,
       0x1fedcba98765432102324,
       0x7fba9edc7865432102891,
       0x7fedcba98765432104511,
       0xfedcba98765432104858,
       0x5fedcba98765432108226] (by decide +kernel)
  · exact via ⟨2,2,[3,3,3,0,0,0,3,0,3,3,3,3,6,3,3,3]⟩
      [0x1dfedcba98765432102318,
       0x1efba9edc7865432102889,
       0x8fba9edc7865432102891,
       0xfedcba987654321028a1] (by decide +kernel)
  · exact via ⟨4,4,[6,6,6,3,3,0,6,3,6,6,6,6,9,3,6,6]⟩
      [0x1efedcba98765432102318,
       0xfedcba98765432102324,
       0x1ffba9edc7865432102889,
       0x9fba9edc7865432102891,
       0x1fedcba987654321028a1] (by decide +kernel)
  · exact via ⟨7,7,[6,10,12,2,0,4,12,6,10,10,10,12,14,8,12,14]⟩
      [0xfedcba98765432102314,
       0x1ffedcba98765432102318,
       0x20fba9edc7865432102889,
       0xafba9edc7865432102891,
       0x2fedcba987654321028a1,
       0x20fedcba98765432104509,
       0xafedcba98765432104511] (by decide +kernel)
  · exact via ⟨5,5,[6,6,6,6,0,0,6,6,6,6,6,6,12,6,12,12]⟩
      [0x1fedcba98765432102314,
       0x20fedcba98765432102318,
       0xfedcba98765432102324,
       0xbfba9edc7865432102891,
       0x3fedcba987654321028a1] (by decide +kernel)

theorem merge2144
    (h2016 : Frontier rows2016)
    (h2080 : Frontier rows2080)
    (h2112 : Frontier rows2112) : Frontier rows2144 := by
  refine extend ?_ links2144
  unfold ext2144
  refine put (fetch h2016 0 rfl) ?_
  refine put (fetch h2080 27 rfl) ?_
  refine put (fetch h2112 28 rfl) ?_
  refine put (fetch h2112 30 rfl) ?_
  refine put (fetch h2112 31 rfl) ?_
  exact noItems

end Eight.Table
