module

public import Lemma040.EightTable

@[expose] public section

namespace Eight.Table
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 12000000

def ext2112 : List Pos := [⟨3,[33216,36352,61440,4673,9282,17026,6402,32783,18516,8984]⟩,
  ⟨3,[33216,36352,61440,4673,9282,17026,6402,32783,18516,17673,10377,8996,8978]⟩,
  ⟨3,[33216,36352,61440,4673,9282,17026,6402,32783,18516,17673,10377,8996,32819]⟩]

theorem links2112 : Linked ext2112 rows2112 := by
  unfold rows2112
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, True.intro⟩
  · exact via ⟨25,25,[42,24,36,24,0,24,42,24,24,42,24,36,42,24,36,60]⟩
      [0x1fedcba98765432102312,
       0xfedcba98765432102318] (by decide +kernel)
  · exact via ⟨7,7,[18,6,18,6,0,0,12,0,0,12,12,12,12,12,12,6]⟩
      [0x3fedcba98765432108033,
       0xfedcba9876543210806a] (by decide +kernel)
  · exact via ⟨5,5,[14,0,12,8,0,0,6,0,4,10,12,12,6,4,0,12]⟩
      [0x3fedcba98765432102312,
       0x2fedcba98765432102318,
       0x4fedcba98765432108033] (by decide +kernel)
  · exact via ⟨3,3,[6,4,4,4,0,0,4,2,4,6,4,6,4,4,4,4]⟩
      [0xfedcba98765432101494,
       0x1fedcba987654321014a4,
       0x5fedcba98765432108033,
       0x2fedcba9876543210806a] (by decide +kernel)
  · exact via ⟨17,17,[42,24,24,12,12,0,30,12,12,30,24,24,30,24,24,24]⟩
      [0x4fba9edc7865432101498,
       0x1e79b8cad65432f014a4,
       0x4fedcba98765432102318,
       0xfedcba98765432102324] (by decide +kernel)
  · exact via ⟨1,1,[2,2,1,1,0,0,1,1,1,2,1,2,2,1,2,2]⟩
      [0x1e79b8cad65432f01494,
       0x5fba9edc7865432101498,
       0x11e79b8cad65432f014a4,
       0xfedcba98765432102314,
       0x5fedcba98765432102318,
       0x1fedcba98765432102324] (by decide +kernel)
  · exact via ⟨5,5,[8,5,12,10,5,0,7,3,10,5,5,11,5,3,2,5]⟩
      [] (by decide +kernel)
  · exact via ⟨7,7,[12,6,12,0,0,0,12,0,6,12,12,18,18,12,12,12]⟩
      [0x7fedcba98765432102318,
       0xfedcba9876543210821a] (by decide +kernel)
  · exact via ⟨43,43,[66,36,84,48,0,36,66,36,48,54,84,48,54,72,60,72]⟩
      [0x8fedcba98765432102318,
       0xfedcba98765432102891] (by decide +kernel)
  · exact via ⟨41,41,[48,60,78,66,0,0,60,42,66,60,66,54,60,42,66,60]⟩
      [0x9fedcba98765432102318,
       0x1fedcba98765432102891,
       0xfedcba987654321028a1] (by decide +kernel)
  · exact via ⟨13,13,[30,12,24,0,12,12,12,0,15,27,15,36,27,0,18,12]⟩
      [0x4fedcba98765432102889] (by decide +kernel)
  · exact via ⟨29,29,[96,24,6,0,0,6,72,0,30,102,0,48,0,30,48,48]⟩
      [0xfedcba987654321014a4,
       0xbfedcba98765432102318] (by decide +kernel)
  · exact via ⟨59,59,[174,84,132,0,84,0,114,0,48,102,84,108,54,72,48,84]⟩
      [0x1fedcba987654321014a4,
       0xcfedcba98765432102318,
       0xfedcba98765432104868] (by decide +kernel)
  · exact via ⟨7,7,[12,6,12,0,0,0,12,0,6,12,12,18,18,12,12,12]⟩
      [0xfedcba98765432108033] (by decide +kernel)
  · exact via ⟨5,5,[10,5,8,4,4,0,6,5,8,10,7,11,6,4,5,7]⟩
      [0xfedcba987654321014a4,
       0x1fedcba98765432108033] (by decide +kernel)
  · exact via ⟨11,11,[18,12,12,0,0,0,18,0,12,30,24,36,18,12,12,24]⟩
      [0x5fedcba9876543210148c,
       0xfedcba98765432101494,
       0x1fedcba987654321014a4,
       0xffedcba98765432102318,
       0x2fedcba98765432108033] (by decide +kernel)
  · exact via ⟨29,29,[84,42,48,0,30,30,42,24,30,60,30,24,42,12,30,42]⟩
      [0x10fedcba98765432102318,
       0xafedcba98765432102889] (by decide +kernel)
  · exact via ⟨11,11,[18,12,12,0,0,0,18,12,12,30,24,24,18,12,12,24]⟩
      [0x11fedcba98765432102318,
       0xfedcba98765432108033] (by decide +kernel)
  · exact via ⟨3,3,[6,4,4,0,0,4,6,0,4,6,4,4,6,4,4,4]⟩
      [0xfedcba98765432101494,
       0xcfedcba98765432102889,
       0x2fedcba98765432102891] (by decide +kernel)
  · exact via ⟨89,89,[162,96,132,72,0,60,162,48,144,150,144,156,150,108,84,144]⟩
      [0x1fedcba98765432101494,
       0x3fedcba98765432102891,
       0xfedcba98765432108033] (by decide +kernel)
  · exact via ⟨1,1,[2,1,1,0,0,0,2,0,1,2,1,2,2,2,2,3]⟩
      [0xafedcba9876543210148c,
       0xfedcba987654321014a4,
       0x14fedcba98765432102318] (by decide +kernel)
  · exact via ⟨5,5,[10,8,4,0,0,0,10,4,8,10,4,8,10,8,8,12]⟩
      [0xbfedcba9876543210148c,
       0x3fedcba98765432101494,
       0x1fedcba987654321014a4,
       0x15fedcba98765432102318,
       0xfedcba98765432104868] (by decide +kernel)
  · exact via ⟨2,2,[5,3,2,0,2,0,4,2,2,4,2,3,4,2,3,3]⟩
      [0x16fba9edc7865432101498,
       0x1e79b8cad65432f014a4,
       0x16fedcba98765432102318,
       0xfedcba98765432102324] (by decide +kernel)
  · exact via ⟨1,1,[6,6,0,0,0,0,6,0,0,0,0,0,0,0,0,6]⟩
      [0x1e79b8cad65432f01494,
       0x17fba9edc7865432101498,
       0x11e79b8cad65432f014a4,
       0xfedcba98765432102314,
       0x17fedcba98765432102318,
       0x1fedcba98765432102324] (by decide +kernel)
  · exact via ⟨7,7,[12,12,6,6,0,0,18,12,6,12,12,6,6,12,12,12]⟩
      [0x18fba9edc7865432101498,
       0x21e79b8cad65432f014a4,
       0x18fedcba98765432102318,
       0x2fedcba98765432102324,
       0xfedcba98765432108033] (by decide +kernel)
  · exact via ⟨13,13,[28,16,16,8,8,0,26,22,18,24,12,16,20,12,20,18]⟩
      [0x19fba9edc7865432101498,
       0x31e79b8cad65432f014a4,
       0x19fedcba98765432102318,
       0x3fedcba98765432102324,
       0x1fedcba98765432108033] (by decide +kernel)
  · exact via ⟨7,7,[12,12,6,6,0,0,9,6,9,12,9,15,15,9,12,12]⟩
      [0x1e79b8cad65432f01494,
       0x1afba9edc7865432101498,
       0x41e79b8cad65432f014a4,
       0xfedcba98765432102314,
       0x1afedcba98765432102318,
       0x4fedcba98765432102324,
       0x2fedcba98765432108033,
       0x1fedcba9876543210806a] (by decide +kernel)
  · exact via ⟨7,7,[12,10,10,8,8,0,10,8,8,8,8,10,8,8,14,10]⟩
      [0x1bfba9edc7865432101498,
       0x51e79b8cad65432f014a4,
       0x1bfedcba98765432102318,
       0x5fedcba98765432102324,
       0xfedcba987654321028a1,
       0x3fedcba98765432108033] (by decide +kernel)
  · exact via ⟨4,4,[6,6,6,6,3,0,6,3,6,6,6,6,6,3,6,6]⟩
      [0x61e79b8cad65432f014a4,
       0x6fedcba98765432102324,
       0xfedcba98765432102891,
       0x1fedcba987654321028a1,
       0x4fedcba98765432108033] (by decide +kernel)
  · exact via ⟨3,3,[4,4,6,6,4,0,0,0,0,6,8,10,4,0,2,4]⟩
      [] (by decide +kernel)
  · exact via ⟨1,1,[2,0,2,0,0,0,2,2,0,4,2,2,0,0,2,2]⟩
      [0x1efba9edc7865432101498,
       0xfedcba9876543210901a] (by decide +kernel)
  · exact via ⟨2,2,[3,3,3,3,3,0,3,0,0,3,3,3,3,3,3,3]⟩
      [0xfedcba987654321014a4] (by decide +kernel)

theorem merge2112
    (h2080 : Frontier rows2080) : Frontier rows2112 := by
  refine extend ?_ links2112
  unfold ext2112
  refine put (fetch h2080 27 rfl) ?_
  refine put (fetch h2080 28 rfl) ?_
  refine put (fetch h2080 31 rfl) ?_
  exact noItems

end Eight.Table
