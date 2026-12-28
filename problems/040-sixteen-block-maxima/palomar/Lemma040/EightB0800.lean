module

public import Lemma040.EightTable

@[expose] public section

namespace Eight.Table
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 12000000

def ext0800 : List Pos := [⟨15,[32976,32992,36096,36352,61440,5185,10306,17538,9264]⟩,
  ⟨15,[32976,32992,51456,36352,61440,6209,16962,9536]⟩,
  ⟨15,[32872,32880,35200,36352,61440,6177,8864,17696]⟩,
  ⟨15,[32820,32824,33216,36352,61440,4688,8800,4768]⟩,
  ⟨15,[32820,32824,33216,36352,61440,4688,9296,16992,5280]⟩,
  ⟨15,[32820,32824,33216,36352,61440,4688,9296,16992,8864]⟩,
  ⟨15,[32820,32824,33216,36352,61440,4688,9296,16992,17552]⟩,
  ⟨15,[32820,32824,33216,36352,61440,4688,9296,16992,18576]⟩,
  ⟨5,[32820,32824,33216,36352,61440,4688,9296,16992]⟩,
  ⟨15,[32820,32824,33216,36352,61440,4688,9296,5264]⟩,
  ⟨15,[32820,32824,33216,36352,61440,4688,9296,8864,5216]⟩,
  ⟨15,[32820,32824,33216,36352,61440,4688,9296,8864,5264]⟩,
  ⟨15,[32820,32824,33216,36352,61440,4688,9296,8864,5280]⟩,
  ⟨15,[32820,32824,33216,36352,61440,4688,9296,8864,5408,6240]⟩]

theorem links0800 : Linked ext0800 rows0800 := by
  unfold rows0800
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, True.intro⟩
  · exact via ⟨0,6,[0,0,1,1,4,2,3,1,0,2,1,1,3,1,0,2]⟩
      [] (by decide +kernel)
  · exact via ⟨0,4,[0,0,0,0,2,1,2,1,1,1,1,1,1,1,1,1]⟩
      [] (by decide +kernel)
  · exact via ⟨1,1,[1,1,0,0,0,1,2,2,2,2,2,1,2,2,1,0]⟩
      [0xffedcba98765432101860,
       0x1fedcba98765432101890,
       0xffecdb9a7865432102860,
       0x1fecdb9a7865432102910,
       0xffba9edc7865432104260,
       0x1fba9edc7865432104310,
       0xffb9aecd8765432104460,
       0x1fb9aecd8765432104490,
       0xfedcba98765432104860] (by decide +kernel)
  · exact via ⟨0,6,[0,0,1,1,4,2,3,1,0,2,1,1,3,1,0,2]⟩
      [] (by decide +kernel)
  · exact via ⟨0,4,[0,0,0,0,0,2,2,2,2,2,0,0,0,2,0,2]⟩
      [] (by decide +kernel)
  · exact via ⟨0,8,[0,0,1,1,6,2,4,0,2,2,2,2,2,4,0,2]⟩
      [] (by decide +kernel)
  · exact via ⟨0,4,[0,0,0,0,2,1,2,1,1,1,1,1,1,1,1,1]⟩
      [] (by decide +kernel)
  · exact via ⟨0,5,[0,0,1,1,3,2,2,1,0,1,1,1,1,1,1,2]⟩
      [] (by decide +kernel)
  · exact via ⟨5,5,[5,5,0,2,1,1,10,10,6,11,9,7,9,11,7,0]⟩
      [0x12fedcba98765432101460,
       0x13fedcba98765432101490,
       0x14fedcba987654321014a0,
       0x5fedcba98765432101520,
       0xcfba9edc8765432101860,
       0x4fedcba98765432101890,
       0x3fedcba98765432102320,
       0xdfb9aecd8765432102860,
       0xef867cdeb9a5432102890,
       0x2fedcba98765432102910,
       0xdfedcba98765432104260,
       0xefced876b9a5432104290,
       0x2fb9aecd8765432104310,
       0xcfecdb9a8765432104460,
       0x4fb9aecd8765432104490,
       0x1fedcba98765432104860,
       0xfedcba98765432104890] (by decide +kernel)
  · exact via ⟨0,5,[0,0,1,1,3,2,3,0,0,1,1,1,1,1,1,2]⟩
      [] (by decide +kernel)
  · exact via ⟨0,5,[0,0,1,1,3,2,2,1,0,1,1,1,1,1,1,2]⟩
      [] (by decide +kernel)
  · exact via ⟨3,3,[3,3,0,1,0,0,7,5,5,5,5,5,5,5,5,0]⟩
      [0x4fecdb9a87654321014a0,
       0x4fecdb9a7865432101520,
       0x5f7869baecd5432101890,
       0x5f7869baced5432101910,
       0x4fedcba987654321022a0,
       0x4fedcba97865432102320,
       0x5f7689abecd5432102890,
       0x5f7689abced5432102910,
       0x5f9ba786ecd5432104290,
       0x5f9ba786ced5432104310,
       0x5f9ab768ecd5432104490,
       0x5f9ab768ced5432104510,
       0xfedcba98765432104890,
       0xfedcba97865432104910] (by decide +kernel)
  · exact via ⟨3,3,[0,0,0,0,2,0,6,2,2,8,8,6,8,8,6,2]⟩
      [] (by decide +kernel)
  · exact via ⟨7,7,[0,0,0,0,12,0,24,0,12,12,24,12,18,18,6,6]⟩
      [0xfedcba9876543210228c] (by decide +kernel)
  · exact via ⟨1,1,[0,0,0,0,6,6,6,0,0,0,0,0,0,0,0,6]⟩
      [0x11fedc867ba94532101460,
       0x17fedcba98765432101490,
       0x5fba9edc87654321014a0,
       0x17fedcba97865432101510,
       0x5fba9edc7865432101520,
       0x16fba9edc8765432101860,
       0xf619eda80cb7f54321890,
       0xf619eda8c0b7f54321910,
       0x11fecd876ba94532102260,
       0x17fecdb9a8765432102290,
       0x5fedcba987654321022a0,
       0x17fecdb9a7865432102310,
       0x5fedcba97865432102320,
       0x16fb9aecd8765432102860,
       0xf61e9d8a0cb7f54322890,
       0xf61e9d8ac0b7f54322910,
       0x16fedcba98765432104260,
       0xf6da819e0cb7f54324290,
       0xf6da819ec0b7f54324310,
       0x16fecdb9a8765432104460,
       0xf6d8a1e90cb7f54324490,
       0xf6d8a1e9c0b7f54324510,
       0x4fedcba98765432104850,
       0x2fedcba98765432104860,
       0x105ea8d970cb6f43214890,
       0x105ea8d97c0b6f43214910,
       0xfedcba9786543210148c,
       0xfedcba9876543210150c,
       0xfecdb9a786543210228c,
       0xfecdb9a876543210230c] (by decide +kernel)
  · exact via ⟨0,4,[0,0,0,0,2,0,2,0,0,2,2,2,2,0,0,2]⟩
      [] (by decide +kernel)
  · exact via ⟨0,6,[0,0,1,1,4,2,2,2,0,2,2,0,2,2,0,2]⟩
      [] (by decide +kernel)
  · exact via ⟨0,8,[0,0,1,1,6,2,2,2,2,2,4,0,4,2,0,2]⟩
      [] (by decide +kernel)
  · exact via ⟨0,6,[0,0,1,1,4,2,2,2,0,2,2,0,2,2,0,2]⟩
      [] (by decide +kernel)
  · exact via ⟨0,6,[0,0,1,1,2,4,1,1,2,0,3,1,3,0,1,2]⟩
      [] (by decide +kernel)
  · exact via ⟨1,1,[1,1,0,1,0,0,1,1,1,2,2,2,2,2,2,0]⟩
      [] (by decide +kernel)
  · exact via ⟨3,3,[3,3,0,3,0,0,5,5,5,5,5,5,5,5,5,0]⟩
      [0x1fedcba98765432101520,
       0xfedcba98765432102320,
       0x1f687ced9ba5432102860,
       0x1fa9b768dce54321042a0] (by decide +kernel)
  · exact via ⟨5,5,[5,5,0,5,0,0,7,7,7,9,9,9,9,9,9,2]⟩
      [] (by decide +kernel)
  · exact via ⟨1,1,[1,1,0,1,0,0,2,2,1,1,2,1,2,2,2,0]⟩
      [] (by decide +kernel)
  · exact via ⟨7,7,[7,7,0,7,0,0,13,13,13,11,11,11,11,11,11,2]⟩
      [] (by decide +kernel)
  · exact via ⟨2,2,[3,3,0,2,0,0,3,3,3,3,3,3,3,3,3,0]⟩
      [0x7fedcba98765432101510,
       0x7fdec9ab8674532101520,
       0x6fedcba98765432102260,
       0x6fb9aecd86754321022a0,
       0x3f9badce8764532102320,
       0x18f8679abedc5432102850,
       0x18fb9a678edc4532102860,
       0x18f9ba876ecd5432104290,
       0x18f687ba9ecd45321042a0,
       0x6f9badce8764532104850,
       0x6fdec9ab8674532104890,
       0x3fedcba98765432104910,
       0x1fdec9ab867453210144c,
       0x1fedcba9876543210148c,
       0x2fedcba9876543210150c,
       0xfedcba9876543210284c,
       0xfdec9ab867453210428c] (by decide +kernel)
  · exact via ⟨3,3,[3,3,0,3,0,0,5,5,5,5,5,5,5,5,5,0]⟩
      [0x18fced867ab94532101520,
       0x4fedcba987654321018a0,
       0x4fab9dec7865432102320,
       0x18fcdea9b8764532102860,
       0x18f687ecdba945321042a0] (by decide +kernel)
  · exact via ⟨3,3,[4,4,0,3,0,0,5,5,5,4,5,4,5,5,5,0]⟩
      [] (by decide +kernel)
  · exact via ⟨5,5,[5,5,0,5,0,0,9,9,9,9,9,9,7,7,7,2]⟩
      [0xbfedcba987654321012a0,
       0x20fdec867b9a45321014a0,
       0x16f786edcab95432101510,
       0x15fced867ab94532101520,
       0x1ca1e75d40c6bf98321850,
       0x2fedcba987654321018a0,
       0x20fdceba98764532102260,
       0xbfecd867b9a54321022a0,
       0x2fecd867b9a5432102320,
       0x1ca17e06c54dbf98322510,
       0x16f768a9becd5432102850,
       0x15fcdea9b8764532102860,
       0x18f9abedc8675432104290,
       0x19f687ecdba945321042a0,
       0x14fdec876ab95432104310,
       0x23f9ab867cde5432104510,
       0x23f9baced8765432104850,
       0x14fdcea9b8675432104890,
       0x1fedcba98765432104910,
       0xfedcba98765432109403,
       0xfecd867b9a543210a043] (by decide +kernel)
  · exact via ⟨1,1,[0,0,0,0,0,0,3,0,0,3,3,3,3,3,0,3]⟩
      [] (by decide +kernel)
  · exact via ⟨2,2,[0,0,0,0,0,0,6,6,6,3,3,3,3,3,3,3]⟩
      [] (by decide +kernel)
  · exact via ⟨2,2,[0,0,0,0,3,6,6,3,3,3,6,0,3,6,0,3]⟩
      [0x1fedcba9876543210184c,
       0xfedcba9876543210484c] (by decide +kernel)

theorem merge0800
    (h0128 : Frontier rows0128)
    (h0512 : Frontier rows0512)
    (h0640 : Frontier rows0640)
    (h0768 : Frontier rows0768) : Frontier rows0800 := by
  refine extend ?_ links0800
  unfold ext0800
  refine put (fetch h0128 0 rfl) ?_
  refine put (fetch h0512 19 rfl) ?_
  refine put (fetch h0640 13 rfl) ?_
  refine put (fetch h0768 16 rfl) ?_
  refine put (fetch h0768 18 rfl) ?_
  refine put (fetch h0768 19 rfl) ?_
  refine put (fetch h0768 21 rfl) ?_
  refine put (fetch h0768 22 rfl) ?_
  refine put (fetch h0768 23 rfl) ?_
  refine put (fetch h0768 27 rfl) ?_
  refine put (fetch h0768 28 rfl) ?_
  refine put (fetch h0768 29 rfl) ?_
  refine put (fetch h0768 30 rfl) ?_
  refine put (fetch h0768 31 rfl) ?_
  exact noItems

end Eight.Table
