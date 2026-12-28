module

public import Lemma040.EightTable

@[expose] public section

namespace Eight.Table
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 12000000

def ext2304 : List Pos := [⟨3,[33216,36352,61440,4673,9282,8836,17537,32783,6282]⟩,
  ⟨3,[33216,36352,61440,4673,9282,8836,17537,32783,17000,6306,10529,5512]⟩,
  ⟨3,[33216,36352,61440,4673,9282,8836,17537,32783,17000,6306,10529,17170,18516]⟩]

theorem links2304 : Linked ext2304 rows2304 := by
  unfold rows2304
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, True.intro⟩
  · exact via ⟨43,43,[68,56,46,20,0,48,84,74,64,90,52,32,48,74,48,68]⟩
      [0xfedc876ba9543120150c,
       0xfedcba9876543210188a,
       0xfcdeb9a867543120484c,
       0x2fedcba98765432104854] (by decide +kernel)
  · exact via ⟨17,17,[27,12,24,12,0,18,33,24,12,36,21,21,27,30,24,27]⟩
      [0x1fedc876ba9543120150c,
       0x2fedcba98765432101588,
       0x1fedcba9876543210188a,
       0x1fcde867b9a543210430a,
       0xfedcba98765432104312] (by decide +kernel)
  · exact via ⟨7,7,[9,9,9,3,0,3,12,9,9,15,12,12,9,9,9,12]⟩
      [] (by decide +kernel)
  · exact via ⟨1,1,[6,0,0,0,0,0,0,0,0,0,0,0,6,0,6,0]⟩
      [] (by decide +kernel)
  · exact via ⟨2,2,[4,2,1,2,0,2,2,3,2,2,3,1,4,3,6,3]⟩
      [0xfedcba98765432104854] (by decide +kernel)
  · exact via ⟨17,17,[33,18,21,0,0,9,36,33,3,36,27,0,42,30,45,30]⟩
      [0x5fedc876ba9543120150c,
       0x5fedcba9876543210188a,
       0xfedcba98765432102909,
       0x3fedcba98765432102921] (by decide +kernel)
  · exact via ⟨2,2,[4,1,2,2,0,2,2,3,1,2,3,2,4,3,6,3]⟩
      [0xfedcba98765432104312] (by decide +kernel)
  · exact via ⟨11,11,[24,9,9,3,0,9,21,15,0,21,21,9,27,12,27,21]⟩
      [0x7fedc876ba9543120150c,
       0x7fedcba9876543210188a,
       0xfedcba98765432102909,
       0x5fedcba98765432102921,
       0x7fcde867b9a543210430a,
       0x1fedcba98765432104312] (by decide +kernel)
  · exact via ⟨2,2,[5,2,1,1,0,2,4,4,2,3,4,2,3,2,3,3]⟩
      [0x8fedc876ba9543120150c,
       0x5fedcba98765432104306,
       0x8fcde867b9a543210430a,
       0x2fedcba98765432104312,
       0x8fcdeb9a867543120484c,
       0xfedcba98765432104854] (by decide +kernel)
  · exact via ⟨1,1,[6,0,0,0,0,0,3,3,0,3,0,0,3,0,3,0]⟩
      [0x9fedc876ba9543120150c,
       0xfedcba98765432101524] (by decide +kernel)
  · exact via ⟨7,7,[17,6,3,6,0,5,12,15,6,12,9,4,12,9,18,11]⟩
      [0xafedc876ba9543120150c,
       0x1fedcba98765432101524,
       0x8fedcba98765432102921,
       0xfedcba98765432104854] (by decide +kernel)
  · exact via ⟨3,3,[6,4,2,0,0,0,6,6,0,6,6,2,6,6,8,6]⟩
      [0xbfedc876ba9543120150c,
       0x2fedcba98765432101524,
       0xfedcba98765432102909,
       0x9fedcba98765432102921] (by decide +kernel)
  · exact via ⟨14,14,[30,12,9,15,0,12,30,24,3,27,24,15,21,21,30,21]⟩
      [0xcfedc876ba9543120150c,
       0x3fedcba98765432101524,
       0xafedcba98765432102921,
       0x9fedcba98765432104306,
       0xfedcba98765432104312] (by decide +kernel)
  · exact via ⟨1,1,[4,0,0,0,0,0,2,2,0,2,2,0,2,2,4,2]⟩
      [0xdfedc876ba9543120150c,
       0xfedc876ba95431201524,
       0xdfedcba9876543210188a,
       0xfedcba987654321018a2] (by decide +kernel)
  · exact via ⟨16,16,[24,18,21,6,0,12,24,27,18,30,27,21,18,33,18,33]⟩
      [0xfcdeb9a86754312014a8,
       0xefedc876ba9543120150c,
       0xefedcba9876543210188a,
       0xfedcba98764532104258,
       0xfedcba98765432104268,
       0xefcde867b9a543210430a,
       0xefcdeb9a867543120484c] (by decide +kernel)
  · exact via ⟨95,95,[120,156,120,12,0,0,180,180,108,198,198,162,72,180,108,162]⟩
      [0x1fcdeb9a86754312014a8,
       0xffedc876ba9543120150c,
       0x1fedcba98764532104258,
       0x1fedcba98765432104268,
       0xfedcba9876543210a029] (by decide +kernel)
  · exact via ⟨7,7,[9,9,12,0,0,0,15,15,12,12,12,6,6,15,9,12]⟩
      [0x2fcdeb9a86754312014a8,
       0x10fedcba9876543210188a,
       0x2fedcba98764532104258,
       0x2fedcba98765432104268,
       0x1fedcba9876543210a029] (by decide +kernel)
  · exact via ⟨3,3,[4,4,4,0,1,2,5,5,3,5,6,4,4,5,4,6]⟩
      [0x3fcdeb9a86754312014a8,
       0x11fedc876ba9543120150c,
       0x11fedcba9876543210188a,
       0x3fedcba98765432104268,
       0x11fcdeb9a867543120484c,
       0x2fedcba9876543210a029] (by decide +kernel)
  · exact via ⟨13,13,[16,20,26,4,0,12,20,26,24,14,8,0,20,34,20,16]⟩
      [0x4fcdeb9a86754312014a8,
       0x12fedcba9876543210188a,
       0x4fedcba98765432104268,
       0x12fcdeb9a867543120484c,
       0x2fedcba987654321048c8] (by decide +kernel)
  · exact via ⟨4,4,[6,6,9,3,0,3,6,6,6,6,6,0,3,9,6,6]⟩
      [0x5fcdeb9a86754312014a8,
       0x13fedcba9876543210188a,
       0xfedcba987654321018a2,
       0x5fedcba98764532104258,
       0x3fedcba987654321048c8] (by decide +kernel)
  · exact via ⟨8,8,[9,12,15,0,0,6,15,15,12,12,6,0,15,21,12,12]⟩
      [0x6fcdeb9a86754312014a8,
       0x14fedcba9876543210188a,
       0xfedcba98765432102909,
       0x6fedcba98764532104258,
       0x6fedcba98765432104268,
       0x14fcdeb9a867543120484c,
       0x4fedcba987654321048c8] (by decide +kernel)
  · exact via ⟨10,10,[24,9,9,0,6,6,15,15,15,15,15,15,15,6,15,18]⟩
      [0x15fedc876ba9543120150c,
       0x15fedcba9876543210188a,
       0x7fedcba98764532104258,
       0x15fcde867b9a543210430a,
       0x15fcdeb9a867543120484c] (by decide +kernel)
  · exact via ⟨6,6,[10,8,6,0,1,5,10,9,8,9,9,10,8,8,10,12]⟩
      [0x16fedc876ba9543120150c,
       0xfedcba98765432101514,
       0x16fedcba9876543210188a,
       0x8fedcba98764532104258,
       0x16fcde867b9a543210430a] (by decide +kernel)
  · exact via ⟨11,11,[24,9,9,0,6,6,18,18,18,18,18,18,15,6,15,24]⟩
      [0x17fedc876ba9543120150c,
       0x17fedcba9876543210188a,
       0x17fcde867b9a543210430a,
       0x17fcdeb9a867543120484c] (by decide +kernel)
  · exact via ⟨3,3,[4,4,3,0,2,0,5,6,5,5,4,4,4,5,4,7]⟩
      [0x18fedc876ba9543120150c,
       0xfedcba98765432101524,
       0xafedcba98764532104258,
       0x18fcdeb9a867543120484c,
       0x1fedcba98765432104864] (by decide +kernel)
  · exact via ⟨47,47,[60,60,60,0,24,12,78,90,66,84,72,60,60,84,60,102]⟩
      [0x19fedc876ba9543120150c,
       0x1fedcba98765432101524,
       0x19fedcba9876543210188a,
       0xfedcba98765432102909,
       0xbfedcba98764532104258,
       0x19fcde867b9a543210430a,
       0x19fcdeb9a867543120484c,
       0x2fedcba98765432104864] (by decide +kernel)
  · exact via ⟨7,7,[12,12,12,0,0,0,12,12,12,18,18,6,0,12,12,6]⟩
      [0x1afedcba9876543210188a] (by decide +kernel)
  · exact via ⟨11,11,[18,18,6,0,0,0,18,0,6,18,24,18,30,24,24,24]⟩
      [] (by decide +kernel)
  · exact via ⟨11,11,[12,15,18,0,6,6,18,15,15,18,21,12,18,21,12,21]⟩
      [0x1cfedcba9876543210188a,
       0xfedcba98765432102909,
       0x1cfcde867b9a543210430a,
       0x1fedcba98765432104348,
       0x1cfcdeb9a867543120484c] (by decide +kernel)
  · exact via ⟨17,17,[16,28,24,0,12,8,20,12,12,30,26,26,28,48,24,34]⟩
      [0xfedcba98765432101524,
       0xffedcba98764532104258] (by decide +kernel)
  · exact via ⟨11,11,[12,18,18,0,0,0,18,18,12,24,24,18,12,24,12,18]⟩
      [0x10fedcba98764532104258,
       0xfedcba9876543210a031] (by decide +kernel)
  · exact via ⟨7,7,[6,15,12,0,6,6,12,9,9,12,9,6,6,15,6,9]⟩
      [0x1ffedc876ba9543120150c,
       0x1ffedcba9876543210188a,
       0xfedcba98765432102909,
       0x4fedcba98765432104348,
       0xefedcba98765432104708,
       0x1ffcdeb9a867543120484c] (by decide +kernel)

theorem merge2304
    (h2272 : Frontier rows2272) : Frontier rows2304 := by
  refine extend ?_ links2304
  unfold ext2304
  refine put (fetch h2272 29 rfl) ?_
  refine put (fetch h2272 30 rfl) ?_
  refine put (fetch h2272 31 rfl) ?_
  exact noItems

end Eight.Table
