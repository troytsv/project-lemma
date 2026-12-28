module

public import Lemma040.EightTable

@[expose] public section

namespace Eight.Table
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 12000000

def ext0160 : List Pos := [⟨15,[32976,32992,36096,36352,61440,5185,6273,5250]⟩,
  ⟨15,[32976,32992,36096,36352,61440,5185,10305,6210]⟩,
  ⟨15,[32976,32992,36096,36352,61440,5185,10369,5250]⟩,
  ⟨15,[32976,32992,36096,36352,61440,5185,9282,6274,5252]⟩,
  ⟨15,[32976,32992,36096,36352,61440,5185,9282,6274,9348]⟩,
  ⟨5,[32976,32992,36096,36352,61440,5185,5186,10308,17540]⟩,
  ⟨15,[32976,32992,36096,36352,61440,5185,10306,9348,18561,6280]⟩,
  ⟨15,[32976,32992,36096,36352,61440,5185,10306,17538,9284]⟩,
  ⟨15,[32976,32992,36096,36352,61440,5185,5186,4992]⟩,
  ⟨15,[32976,32992,36096,36352,61440,5185,5186,6276,9348]⟩,
  ⟨5,[32976,32992,36096,36352,61440,5185,5186,10308,6280]⟩,
  ⟨5,[32976,32992,36096,36352,61440,5185,5186,6276]⟩,
  ⟨15,[32976,32992,36096,36352,61440,5185,5186,9024]⟩,
  ⟨15,[32976,32992,36096,36352,61440,5185,5186,10308,6192]⟩,
  ⟨15,[32976,32992,36096,36352,61440,5185,5186,10308,9264]⟩,
  ⟨15,[32976,32992,36096,36352,61440,5185,5186,10308,9348]⟩,
  ⟨5,[32976,32992,36096,36352,61440,5185,5186,10308,9352]⟩,
  ⟨15,[32976,32992,36096,36352,61440,5185,5186,10308,14464]⟩]

theorem links0160 : Linked ext0160 rows0160 := by
  unfold rows0160
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, True.intro⟩
  · exact via ⟨1,1,[0,2,2,2,0,2,0,1,0,2,0,1,1,2,2,0]⟩
      [0xdfedcba98765432101830,
       0x9fedc7654ba9832101884,
       0xafedcba98765432101888,
       0xefedcba98765432102430,
       0xffedcba98765432102484,
       0x10fedcba98765432102488,
       0x11fedcba98765432103880,
       0x5fedcba98765432104484,
       0x9a2d7c610bf983e545880,
       0xf62dbca107f543e986480] (by decide +kernel)
  · exact via ⟨0,6,[0,0,0,0,1,1,2,2,1,1,2,2,2,2,2,4]⟩
      [] (by decide +kernel)
  · exact via ⟨0,6,[1,1,0,0,0,0,2,2,1,1,4,2,2,2,2,2]⟩
      [] (by decide +kernel)
  · exact via ⟨5,5,[0,0,6,6,0,0,0,12,0,0,0,12,12,24,6,18]⟩
      [] (by decide +kernel)
  · exact via ⟨1,1,[0,0,0,0,0,0,6,0,0,0,6,0,6,0,0,6]⟩
      [0xcfedcba98765432101380,
       0xcfedc7654ba9832101830,
       0xffedcba98765432101884,
       0xffedcba98765423101888,
       0x10fedcba98765432102340,
       0x10fedc7654ba9832102430,
       0x3fedc7654ba9832102484,
       0x3fedc7654ba9823102488,
       0x3fedcba98765432102844,
       0x3fedcba98765423102848,
       0x2fedcba98765432103880,
       0x10fdecba98765432104340,
       0x10fdec7654ba9832104430,
       0x3fdec7654ba9832104484,
       0x3fdec7654ba9823104488,
       0x3fdecba98765432104844,
       0x3fdecba98765423104848,
       0x2fdecba98765432105880,
       0x1fedcba98765432106480,
       0x1fedc7654ba9832106840,
       0xfedcba89764532102883,
       0xfdecba89764532104883] (by decide +kernel)
  · exact via ⟨0,7,[2,2,0,0,1,1,5,2,1,1,2,2,5,0,0,2]⟩
      [] (by decide +kernel)
  · exact via ⟨0,4,[0,0,0,0,0,0,0,2,2,2,2,2,2,0,0,2]⟩
      [] (by decide +kernel)
  · exact via ⟨0,4,[0,0,0,0,2,2,2,2,0,0,2,0,2,0,0,2]⟩
      [] (by decide +kernel)
  · exact via ⟨0,4,[0,0,0,0,0,0,0,2,2,2,2,2,2,0,0,2]⟩
      [] (by decide +kernel)
  · exact via ⟨1,1,[0,3,3,0,0,3,0,0,0,3,0,0,0,1,1,0]⟩
      [] (by decide +kernel)
  · exact via ⟨0,6,[2,0,2,0,1,1,2,4,0,0,2,2,2,2,0,2]⟩
      [] (by decide +kernel)
  · exact via ⟨4,4,[2,9,9,4,0,11,0,7,0,6,0,2,7,9,4,0]⟩
      [] (by decide +kernel)
  · exact via ⟨7,7,[6,12,12,12,0,13,0,6,0,13,0,6,16,12,12,0]⟩
      [0x3fedcba98765432101380,
       0x3fedc7654ba9831201830,
       0x2fedcba98765432101888,
       0xffedcba98675430122482,
       0xffedc6754ba9831022844,
       0x1fedcba98765432102881,
       0xffdecba98675430124482,
       0xffdec6754ba9831024844,
       0x1fdecba98765432104881,
       0xfedc7645ba8931202344,
       0xfedcba89764532102432,
       0xfdec7645ba8931204344,
       0xfdecba89764532104432] (by decide +kernel)
  · exact via ⟨0,4,[0,0,0,0,0,0,2,0,2,2,2,2,0,2,0,2]⟩
      [] (by decide +kernel)
  · exact via ⟨0,7,[1,2,2,0,1,1,5,2,0,0,3,2,3,2,0,2]⟩
      [] (by decide +kernel)
  · exact via ⟨0,7,[1,2,2,0,1,1,5,2,0,0,3,2,3,2,0,2]⟩
      [] (by decide +kernel)
  · exact via ⟨6,6,[3,17,8,8,0,0,0,3,0,11,0,5,14,17,17,0]⟩
      [] (by decide +kernel)
  · exact via ⟨7,7,[6,12,12,12,0,13,0,1,0,13,0,6,11,17,17,0]⟩
      [0x14fedc7654ba9832101882,
       0x2fedcba98765432102484,
       0x15fecd7654ba9832012881,
       0x1fedcba98765432103880,
       0x18fecdba98765431024484,
       0xfedcba89764532101382] (by decide +kernel)
  · exact via ⟨0,6,[0,0,0,0,1,1,2,2,1,1,2,2,2,2,2,4]⟩
      [] (by decide +kernel)
  · exact via ⟨0,6,[1,1,0,0,1,1,4,2,0,0,3,1,2,2,2,2]⟩
      [] (by decide +kernel)
  · exact via ⟨1,1,[0,0,0,0,0,6,6,0,0,0,0,0,6,0,0,0]⟩
      [] (by decide +kernel)
  · exact via ⟨1,1,[3,3,0,0,0,0,3,0,0,0,3,3,3,3,0,0]⟩
      [0xfedcba89764532101330] (by decide +kernel)
  · exact via ⟨1,1,[0,0,0,0,0,0,6,6,0,0,0,0,6,0,0,6]⟩
      [0x10fedcba98765432101340,
       0xffedcba98765432101380,
       0xefedcba98765432101430,
       0x16fedc6754ba9832011482,
       0x9fedcba98765432101484,
       0x9fedcba98765423101488,
       0xefedcab98765432011830,
       0x16fedc7654ba9832101881,
       0x9fedcab98765432011884,
       0x9fedcab98765423011888,
       0x8fedcba98765432102340,
       0x17fedcab98765432012442,
       0x4fedcba98765431202444,
       0x4fedcba98765413202448,
       0x18fedc6754ba9832012482,
       0x17fedcba98765432102841,
       0x4fedcab98765431022844,
       0x4fedcab98765413022848,
       0x18fedc7654ba9832102881,
       0x3fedcba98765432103480,
       0x3fedcab98765432013880,
       0x8fdecba98765432104340,
       0x17fdecab98765432014442,
       0x4fdecba98765431204444,
       0x4fdecba98765413204448,
       0x18fdec6754ba9832014482,
       0x17fdecba98765432104841,
       0x4fdecab98765431024844,
       0x4fdecab98765413024848,
       0x18fdec7654ba9832104881,
       0x3fdecba98765432105480,
       0x3fdecab98765432015880,
       0x2fedcba98765432106440,
       0x2fedcab98765432016840,
       0xfedcab89764532012432,
       0xfedcba89764532102831,
       0xfdecab89764532014432,
       0xfdecba89764532104831] (by decide +kernel)
  · exact via ⟨0,4,[0,0,0,0,0,0,2,0,2,2,2,2,2,0,0,2]⟩
      [] (by decide +kernel)
  · exact via ⟨0,6,[2,2,0,0,1,1,4,2,0,0,2,2,2,2,0,2]⟩
      [] (by decide +kernel)
  · exact via ⟨0,6,[2,2,0,0,1,1,4,2,0,0,2,2,2,2,0,2]⟩
      [] (by decide +kernel)
  · exact via ⟨4,4,[6,6,6,6,0,4,0,0,0,11,7,7,7,7,5,0]⟩
      [0x20fedc6754ab9802134448,
       0x20fecdab98765423014482,
       0x20fecd7654ab9820314844,
       0x20fedcba98765432104881] (by decide +kernel)
  · exact via ⟨0,4,[0,0,0,0,0,0,2,0,2,2,2,2,0,2,0,2]⟩
      [] (by decide +kernel)
  · exact via ⟨0,8,[2,4,0,0,1,1,6,2,0,0,4,2,2,2,2,2]⟩
      [] (by decide +kernel)
  · exact via ⟨0,6,[1,1,0,1,1,4,2,2,0,2,0,2,2,2,0,2]⟩
      [] (by decide +kernel)
  · exact via ⟨2,2,[0,2,3,0,5,0,3,3,3,3,3,1,0,3,3,4]⟩
      [0xfedcba987654321012c0,
       0x24b1d673c0eaf982541340,
       0x24b1d670e3caf9825414c0] (by decide +kernel)
  · exact via ⟨0,6,[0,0,2,0,1,1,2,4,0,0,2,2,2,2,2,2]⟩
      [] (by decide +kernel)

theorem merge0160
    (h0064 : Frontier rows0064)
    (h0096 : Frontier rows0096)
    (h0128 : Frontier rows0128) : Frontier rows0160 := by
  refine extend ?_ links0160
  unfold ext0160
  refine put (fetch h0064 23 rfl) ?_
  refine put (fetch h0064 31 rfl) ?_
  refine put (fetch h0096 13 rfl) ?_
  refine put (fetch h0096 15 rfl) ?_
  refine put (fetch h0096 17 rfl) ?_
  refine put (fetch h0096 26 rfl) ?_
  refine put (fetch h0096 30 rfl) ?_
  refine put (fetch h0128 1 rfl) ?_
  refine put (fetch h0128 15 rfl) ?_
  refine put (fetch h0128 19 rfl) ?_
  refine put (fetch h0128 23 rfl) ?_
  refine put (fetch h0128 25 rfl) ?_
  refine put (fetch h0128 26 rfl) ?_
  refine put (fetch h0128 27 rfl) ?_
  refine put (fetch h0128 28 rfl) ?_
  refine put (fetch h0128 29 rfl) ?_
  refine put (fetch h0128 30 rfl) ?_
  refine put (fetch h0128 31 rfl) ?_
  exact noItems

end Eight.Table
