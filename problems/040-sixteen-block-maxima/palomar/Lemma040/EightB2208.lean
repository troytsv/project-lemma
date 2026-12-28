module

public import Lemma040.EightTable

@[expose] public section

namespace Eight.Table
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 12000000

def ext2208 : List Pos := [⟨3,[33216,36352,61440,4673,9282,17026,6402,32783]⟩,
  ⟨3,[33216,36352,61440,4673,9282,17026,6402,18544,36906,5284]⟩,
  ⟨3,[33216,36352,61440,4673,9282,17026,6402,18544,36906,18508]⟩,
  ⟨3,[33216,36352,61440,4673,9282,17026,6402,18544,36906,10377,8996,8984,5268]⟩]

theorem links2208 : Linked ext2208 rows2208 := by
  unfold rows2208
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, True.intro⟩
  · exact via ⟨43,43,[34,68,0,60,22,60,62,36,66,66,46,62,94,66,52,68]⟩
      [0x3fedcba98765432101494,
       0x2fedcba9876543210484c,
       0xfedcba98765342108017,
       0xfedcba98763254108033] (by decide +kernel)
  · exact via ⟨1,1,[0,0,0,2,0,0,2,0,0,2,0,0,6,4,4,2]⟩
      [] (by decide +kernel)
  · exact via ⟨1,1,[0,0,0,0,0,0,0,3,0,3,0,0,3,3,6,3]⟩
      [] (by decide +kernel)
  · exact via ⟨25,25,[6,28,14,10,0,14,36,40,14,54,60,40,36,54,60,62]⟩
      [0x1fedcba98765432101258,
       0x2fedcba98765432102318,
       0xfedcba98765432102330] (by decide +kernel)
  · exact via ⟨1,1,[0,0,0,2,0,0,2,0,4,2,0,4,6,0,0,2]⟩
      [] (by decide +kernel)
  · exact via ⟨1,1,[0,0,0,0,0,0,0,0,3,3,3,6,3,0,0,3]⟩
      [] (by decide +kernel)
  · exact via ⟨25,25,[6,28,14,10,0,14,36,60,54,54,40,60,36,14,40,62]⟩
      [0x1fedcba98765432101258,
       0x5fedcba98765432102318,
       0xfedcba98765432102330] (by decide +kernel)
  · exact via ⟨3,3,[3,5,5,3,5,5,0,0,0,0,8,4,0,8,4,5]⟩
      [0x6fedcba98765432102318,
       0x3fedcba98765432102a88,
       0xfedcba98765432104708] (by decide +kernel)
  · exact via ⟨41,41,[120,36,24,0,30,30,30,24,24,144,24,78,144,24,78,36]⟩
      [0x7fedcba98765432102318,
       0xfedcba9876543210804e] (by decide +kernel)
  · exact via ⟨1,1,[0,2,2,2,0,0,0,0,0,2,0,2,4,2,4,0]⟩
      [0x9fedcba98765342108017,
       0x9fedcba98763542108027] (by decide +kernel)
  · exact via ⟨5,5,[0,24,6,0,0,6,0,24,6,6,0,0,0,6,24,0]⟩
      [0xfedcba9876543210124c] (by decide +kernel)
  · exact via ⟨1,1,[0,0,3,3,0,0,0,0,0,3,0,3,3,0,3,0]⟩
      [0xbfedcba98765342108017,
       0xbfedcba98763542108027] (by decide +kernel)
  · exact via ⟨2,2,[0,0,3,0,0,3,0,0,3,0,9,9,0,3,0,9]⟩
      [0xfedcba9876543210124c] (by decide +kernel)
  · exact via ⟨1,1,[0,0,0,3,0,0,6,0,0,3,3,0,3,3,0,0]⟩
      [0xfedcba98765432108807] (by decide +kernel)
  · exact via ⟨1,1,[0,0,0,3,0,0,6,0,0,3,3,0,3,3,0,0]⟩
      [0x3fedcba9876543210c007] (by decide +kernel)
  · exact via ⟨3,3,[3,5,5,3,5,5,0,0,0,0,8,4,0,8,4,5]⟩
      [0x1fedcba987654321028c8,
       0xfedcba98765432104548,
       0x11fedcba9876543210484c] (by decide +kernel)
  · exact via ⟨1,1,[0,0,0,4,0,0,2,0,0,6,0,2,6,0,2,0]⟩
      [0x10fedcba98765342108017,
       0x10fedcba98763542108027,
       0x3fedcba98765432108807,
       0x5fedcba9876543210c007] (by decide +kernel)
  · exact via ⟨29,29,[0,50,18,46,34,34,10,40,40,42,40,48,42,40,48,50]⟩
      [0xfedcba9876543210124c,
       0x13fedcba9876543210484c,
       0x11fedcba98765342108017,
       0x11fedcba98763542108027,
       0x11fedcba98763254108033,
       0x1fedcba98765432108047,
       0x4fedcba98765432108807,
       0x6fedcba9876543210c007] (by decide +kernel)
  · exact via ⟨1,1,[1,1,0,0,0,1,3,1,3,0,2,2,3,2,0,2]⟩
      [0x11fedcba98765432102318,
       0xefedcba98765432102a88,
       0xbfedcba98765432104708,
       0x14fedcba9876543210484c,
       0x12fedcba98765342108017,
       0x12fedcba98763542108027,
       0x12fedcba98763254108033,
       0x9fedcba98765432108213,
       0xfedcba9876543210821a,
       0x7fedcba9876543210c007] (by decide +kernel)
  · exact via ⟨17,17,[24,24,6,0,6,24,24,30,24,24,30,24,30,24,24,24]⟩
      [0x12fedcba98765432102318,
       0x15fedcba9876543210484c,
       0x13fedcba98765342108017] (by decide +kernel)
  · exact via ⟨7,7,[0,12,0,0,0,6,12,18,12,12,6,12,18,12,12,18]⟩
      [0x13fedcba98765432102318,
       0x1fedcba98765432104509,
       0xfedcba98765432104521,
       0x16fedcba9876543210484c,
       0x14fedcba98765342108017,
       0x14fedcba98763542108027,
       0x14fedcba98763254108033] (by decide +kernel)
  · exact via ⟨10,10,[9,18,0,9,0,15,15,12,15,15,12,15,21,15,15,18]⟩
      [0xfedcba98765432101494,
       0x14fedcba98765432102318,
       0x17fedcba9876543210484c,
       0x15fedcba98765342108017] (by decide +kernel)
  · exact via ⟨25,25,[18,36,0,18,24,24,42,36,36,36,36,42,54,36,42,36]⟩
      [0xfedcba98765432102324,
       0x16fedcba98765342108017,
       0x16fedcba9876532410801b,
       0x16fedcba98763542108027,
       0x16fedcba9876352410802b,
       0x16fedcba98763254108033] (by decide +kernel)
  · exact via ⟨23,23,[30,36,0,12,24,12,54,24,36,30,48,36,42,36,12,36]⟩
      [0x1fedcba98765432102324,
       0x19fedcba9876543210484c,
       0x17fedcba98765342108017] (by decide +kernel)
  · exact via ⟨1,1,[1,2,0,0,0,0,2,2,1,2,2,2,2,1,2,2]⟩
      [0xfedcba98765432102318,
       0x2fedcba98765432102324,
       0x1fedcba98765432102330,
       0x18fedcba98765342108017,
       0x18fedcba9876532410801b,
       0x18fedcba98763542108027,
       0x18fedcba98763254108033] (by decide +kernel)
  · exact via ⟨7,7,[6,12,0,6,6,6,12,6,12,6,6,12,18,12,12,12]⟩
      [0xfedcba98765432101494,
       0x1afedcba987654321014a4,
       0x3fedcba98765432102324,
       0x19fedcba98765342108017,
       0x19fedcba98763542108027] (by decide +kernel)
  · exact via ⟨2,2,[0,3,0,0,3,3,3,3,3,3,3,3,3,3,3,3]⟩
      [0xfedcba98765432102889,
       0x1b8ce79da65432f04509,
       0x1cfedcba9876543210484c,
       0x1afedcba98765342108017,
       0x1afedcba9876352410802b] (by decide +kernel)
  · exact via ⟨4,4,[3,6,0,3,6,6,6,6,6,6,3,6,9,3,6,6]⟩
      [0xfedcba98765432102324,
       0x1fedcba98765432102889,
       0x11b8ce79da65432f04509,
       0x1dfedcba9876543210484c,
       0x1bfedcba98765342108017] (by decide +kernel)
  · exact via ⟨7,7,[6,12,0,0,6,12,12,6,12,12,6,12,24,6,12,12]⟩
      [0xfedcba98765432102318,
       0x2fedcba98765432102889,
       0x21b8ce79da65432f04509,
       0x1efedcba9876543210484c,
       0x1cfedcba98765342108017,
       0x1cfedcba9876532410801b] (by decide +kernel)
  · exact via ⟨2,2,[1,4,0,0,1,1,5,2,2,7,2,3,7,2,3,4]⟩
      [0x3fedcba98765432102889,
       0x1b8ce79da65432f028a1,
       0x31b8ce79da65432f04509,
       0xfedcba98765432104521,
       0x1ffedcba9876543210484c,
       0x1dfedcba98765342108017,
       0x1dfedcba9876532410801b,
       0x1dfedcba98763542108027,
       0x1dfedcba9876352410802b,
       0x1dfedcba98763254108033] (by decide +kernel)
  · exact via ⟨3,3,[2,6,0,0,4,4,6,4,2,8,6,4,4,4,4,6]⟩
      [] (by decide +kernel)
  · exact via ⟨1,1,[0,0,6,0,0,0,6,0,0,0,0,6,0,0,6,0]⟩
      [0x1ffedcba9876532410801b,
       0x1ffedcba9876352410802b,
       0x1fba9edc786453210821a,
       0x1fba9edc786543210822a,
       0x1fedcba9876453210901a,
       0x1fedcba9876543210902a] (by decide +kernel)

theorem merge2208
    (h2176 : Frontier rows2176) : Frontier rows2208 := by
  refine extend ?_ links2208
  unfold ext2208
  refine put (fetch h2176 10 rfl) ?_
  refine put (fetch h2176 15 rfl) ?_
  refine put (fetch h2176 30 rfl) ?_
  refine put (fetch h2176 31 rfl) ?_
  exact noItems

end Eight.Table
