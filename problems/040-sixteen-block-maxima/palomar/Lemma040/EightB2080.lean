module

public import Lemma040.EightTable

@[expose] public section

namespace Eight.Table
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 12000000

def ext2080 : List Pos := [⟨3,[33216,36352,61440,4673,9282,17026,6402,32783,18516,10373]⟩,
  ⟨3,[33216,36352,61440,4673,9282,17026,6402,32783,18516,8984,5260]⟩,
  ⟨3,[33216,36352,61440,4673,9282,17026,6402,32783,18516,8984,5268,17681]⟩,
  ⟨3,[33216,36352,61440,4673,9282,17026,6402,32783,18516,8984,5268,10377]⟩,
  ⟨3,[33216,36352,61440,4673,9282,17026,6402,32783,18516,8984,5268,17697,10401]⟩]

theorem links2080 : Linked ext2080 rows2080 := by
  unfold rows2080
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, True.intro⟩
  · exact via ⟨7,7,[0,18,6,0,6,0,36,6,18,0,24,0,6,18,0,18]⟩
      [0x21b8ce79da65432f02891,
       0x4fedcba987654321028a1] (by decide +kernel)
  · exact via ⟨3,3,[6,4,4,0,4,0,6,0,4,6,4,4,6,4,4,4]⟩
      [0x2fedcba9876543210148c,
       0x4fedcba98765432102889,
       0x5fedcba987654321028a1] (by decide +kernel)
  · exact via ⟨1,1,[2,1,1,1,1,0,1,1,1,2,1,1,2,1,2,2]⟩
      [0xfedcba98765432102324,
       0x6fedcba987654321028a1,
       0x1fedcba98765432108072] (by decide +kernel)
  · exact via ⟨5,5,[6,8,4,4,8,0,6,6,6,14,6,6,6,6,6,8]⟩
      [0x3fedcba98765432102885,
       0x6fedcba98765432102889,
       0x1b8ce79da65432f028a1,
       0x3fba9edc7865432104505,
       0x61b8ce79da65432f04509,
       0xfedcba98765432104521] (by decide +kernel)
  · exact via ⟨31,31,[30,36,36,24,36,0,54,36,48,54,36,36,54,48,36,60]⟩
      [0x7fedcba98765432102889,
       0x11b8ce79da65432f028a1,
       0x71b8ce79da65432f04509,
       0x1fedcba98765432104521,
       0xfedcba98765432108033] (by decide +kernel)
  · exact via ⟨17,17,[42,24,0,24,24,12,30,12,12,30,12,24,30,12,24,24]⟩
      [0x5fedcba98765432102885,
       0x5fba9edc7865432104505] (by decide +kernel)
  · exact via ⟨1,1,[3,2,0,0,2,0,2,1,1,2,1,1,2,1,1,2]⟩
      [0xfedcba98765432104868] (by decide +kernel)
  · exact via ⟨1,1,[2,2,0,0,0,0,2,0,2,2,0,2,2,2,2,2]⟩
      [0xfedcba98765432101498] (by decide +kernel)
  · exact via ⟨1,1,[2,2,0,0,1,0,2,0,2,2,1,2,2,2,1,2]⟩
      [0x3fedcba98765432101494,
       0x1fedcba98765432101498,
       0xfedcba98765432104868] (by decide +kernel)
  · exact via ⟨1,1,[2,2,0,0,0,0,2,0,2,2,0,2,2,2,2,2]⟩
      [0xafedcba9876543210148c] (by decide +kernel)
  · exact via ⟨49,49,[78,96,24,12,12,0,90,12,84,102,84,120,90,84,48,96]⟩
      [0xbfedcba9876543210148c,
       0x5fedcba98765432101494,
       0xfedcba98765432104868,
       0x1fedcba98765432108033] (by decide +kernel)
  · exact via ⟨1,1,[2,1,1,1,1,0,3,1,1,1,2,1,1,2,1,1]⟩
      [] (by decide +kernel)
  · exact via ⟨21,21,[34,24,20,24,24,0,54,24,32,26,32,20,26,24,28,24]⟩
      [0xcfedcba98765432102885,
       0xfedcba987654321028a1] (by decide +kernel)
  · exact via ⟨2,2,[9,0,0,9,3,0,3,0,0,9,0,3,0,0,3,0]⟩
      [0xefedcba9876543210148c] (by decide +kernel)
  · exact via ⟨71,71,[174,84,0,84,96,36,138,12,12,126,108,96,126,108,96,84]⟩
      [0xffedcba9876543210148c,
       0xfedcba9876543210230c,
       0x1fedcba9876543210484c] (by decide +kernel)
  · exact via ⟨17,17,[30,36,0,36,12,0,66,6,30,18,30,12,18,18,12,36]⟩
      [0x10fedcba9876543210148c,
       0xfedcba987654321028a1] (by decide +kernel)
  · exact via ⟨31,31,[60,42,0,42,72,30,0,24,0,132,24,42,24,30,72,42]⟩
      [0xbfedcba98765432101494,
       0xfedcba9876543210806a] (by decide +kernel)
  · exact via ⟨1,1,[6,0,0,0,6,0,6,0,0,0,0,0,0,0,0,0]⟩
      [] (by decide +kernel)
  · exact via ⟨17,17,[42,12,12,24,12,0,24,0,30,0,0,24,66,36,30,12]⟩
      [0x9fedcba98765432108033,
       0x2fedcba9876543210806a,
       0xfedcba98765432108072,
       0x1fedcba98765432108232] (by decide +kernel)
  · exact via ⟨5,5,[10,4,4,4,4,0,4,4,4,8,4,6,14,10,12,8]⟩
      [0xfedcba98765432104868,
       0xafedcba98765432108033,
       0x3fedcba9876543210806a,
       0x1fedcba98765432108072,
       0x2fedcba98765432108232] (by decide +kernel)
  · exact via ⟨7,7,[12,6,6,6,6,0,6,6,6,12,6,6,18,12,18,12]⟩
      [0xfedcba987654321028a1] (by decide +kernel)
  · exact via ⟨3,3,[6,4,0,4,4,0,6,0,4,6,4,4,6,4,4,4]⟩
      [0x16fedcba9876543210148c,
       0x15fedcba98765432102885,
       0x1fedcba987654321028a1] (by decide +kernel)
  · exact via ⟨19,19,[36,18,6,18,24,0,36,18,36,36,18,24,36,18,24,36]⟩
      [0x17fedcba9876543210148c,
       0x11fedcba98765432101494,
       0x16fedcba98765432102885,
       0x2fedcba987654321028a1,
       0x1fedcba98765432103484,
       0x9fedcba9876543210484c,
       0xfedcba98765432104868,
       0x6fedcba9876543210806a] (by decide +kernel)
  · exact via ⟨31,31,[30,36,24,36,36,0,54,36,36,54,36,48,54,36,48,60]⟩
      [0x17fedcba98765432102885,
       0x1b8ce79da65432f028a1,
       0x17fba9edc7865432104505,
       0xfedcba98765432104521,
       0xefedcba98765432108033] (by decide +kernel)
  · exact via ⟨3,3,[4,4,0,2,0,0,6,2,6,6,2,6,6,6,6,8]⟩
      [0x19fedcba9876543210148c,
       0xfedcba98765432101498,
       0xffedcba98765432108033] (by decide +kernel)
  · exact via ⟨4,4,[6,5,2,0,0,0,8,3,8,8,3,7,8,8,7,11]⟩
      [0x1afedcba9876543210148c,
       0x14fedcba98765432101494,
       0xfedcba98765432104868,
       0x10fedcba98765432108033] (by decide +kernel)
  · exact via ⟨5,5,[8,6,2,2,2,0,10,6,8,10,6,8,8,8,8,12]⟩
      [0x1bfedcba9876543210148c,
       0x15fedcba98765432101494,
       0x2fedcba98765432101498,
       0xfedcba98765432102324,
       0x1fedcba98765432104868] (by decide +kernel)
  · exact via ⟨34,34,[54,54,12,12,15,0,66,36,57,63,36,57,63,57,57,72]⟩
      [0x1cfedcba9876543210148c,
       0x16fedcba98765432101494,
       0x3fedcba98765432101498,
       0xfedcba9876543210230c,
       0x1fedcba98765432102324,
       0x2fedcba98765432104868,
       0x12fedcba98765432108033,
       0x10fedcba98765432108226] (by decide +kernel)
  · exact via ⟨9,9,[18,20,8,4,8,0,22,8,12,14,16,8,14,20,8,8]⟩
      [] (by decide +kernel)
  · exact via ⟨1,1,[6,0,6,0,0,0,0,0,0,6,0,0,0,0,0,0]⟩
      [] (by decide +kernel)
  · exact via ⟨1,1,[6,0,6,0,0,0,6,0,0,0,0,0,0,0,0,0]⟩
      [] (by decide +kernel)
  · exact via ⟨7,7,[18,12,12,0,0,0,18,0,0,18,12,12,6,12,12,12]⟩
      [0x1fedcba98765432101494,
       0xfedcba987654321014a4,
       0x3fedcba98765432102318] (by decide +kernel)

theorem merge2080
    (h2016 : Frontier rows2016)
    (h2048 : Frontier rows2048) : Frontier rows2080 := by
  refine extend ?_ links2080
  unfold ext2080
  refine put (fetch h2016 0 rfl) ?_
  refine put (fetch h2048 11 rfl) ?_
  refine put (fetch h2048 18 rfl) ?_
  refine put (fetch h2048 22 rfl) ?_
  refine put (fetch h2048 31 rfl) ?_
  exact noItems

end Eight.Table
