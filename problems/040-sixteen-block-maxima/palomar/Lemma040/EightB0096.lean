module

public import Lemma040.EightTable

@[expose] public section

namespace Eight.Table
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 12000000

def ext0096 : List Pos := [⟨15,[32976,32992,36096,36352,61440,5185,6273,9345]⟩,
  ⟨15,[32976,32992,36096,36352,61440,5185,10305,4928]⟩,
  ⟨15,[32976,32992,36096,36352,61440,5185,10305,6192]⟩,
  ⟨15,[32976,32992,36096,36352,61440,5185,10305,6210]⟩]

theorem links0096 : Linked ext0096 rows0096 := by
  unfold rows0096
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, True.intro⟩
  · exact via ⟨0,6,[2,2,0,0,0,0,2,2,1,1,2,4,2,2,0,2]⟩
      [] (by decide +kernel)
  · exact via ⟨0,6,[4,0,0,0,1,1,4,2,0,0,2,2,2,2,0,2]⟩
      [] (by decide +kernel)
  · exact via ⟨0,5,[2,0,0,0,1,1,3,2,1,1,1,1,1,1,1,2]⟩
      [] (by decide +kernel)
  · exact via ⟨0,8,[4,2,0,0,1,1,6,2,0,0,4,2,2,2,2,2]⟩
      [] (by decide +kernel)
  · exact via ⟨0,6,[2,2,0,0,1,1,2,4,0,0,2,2,2,0,2,2]⟩
      [] (by decide +kernel)
  · exact via ⟨0,4,[0,0,0,0,2,2,2,2,0,0,2,0,0,2,0,2]⟩
      [] (by decide +kernel)
  · exact via ⟨0,6,[2,2,0,0,0,0,1,3,1,1,4,2,1,2,1,2]⟩
      [] (by decide +kernel)
  · exact via ⟨0,6,[4,0,0,0,0,0,4,2,0,0,4,2,2,2,2,0]⟩
      [] (by decide +kernel)
  · exact via ⟨7,7,[6,12,12,12,0,13,0,6,0,13,0,6,6,17,17,0]⟩
      [0x3fedcba98765432101882,
       0x3fedcba98765431201884,
       0x3fedcba98765413201888,
       0x2fedcba98765432102430,
       0x1fedcba98765432102482,
       0x1fedcba98765431202484,
       0x1fedcba98765413202488,
       0xfedcba98765432103880,
       0x2fdec7654ba9832104340,
       0x1fdec7654ba9832104842,
       0x1fdec7654ba9831204844,
       0x1fdec7654ba9813204848,
       0xfdec7654ba9832105880] (by decide +kernel)
  · exact via ⟨0,5,[1,0,0,0,0,0,1,2,1,1,2,3,2,1,2,2]⟩
      [] (by decide +kernel)
  · exact via ⟨1,1,[2,0,0,0,0,0,4,2,0,0,2,2,2,2,2,4]⟩
      [] (by decide +kernel)
  · exact via ⟨1,1,[3,0,0,0,0,0,6,0,0,0,3,3,3,3,0,3]⟩
      [0xcfedcba98765432101340,
       0xdfedcba98765432101830,
       0xefedcba98765432101842,
       0xefedcba98765431201844,
       0xefedcba98765413201848,
       0xbfedc7654ba9832101881,
       0xafedcba98765432101882,
       0xafedcba98765431201884,
       0xafedcba98765413201888,
       0xcfecdab98765432102340,
       0xdfecdab98765432102430,
       0xefecdab98765432102442,
       0xefecdab98765431202444,
       0xefecdab98765413202448,
       0xbfecd6754ba9832102481,
       0xafecdab98765432102482,
       0xafecdab98765431202484,
       0xafecdab98765413202488,
       0x9fedcba98765432103480,
       0x9fecdab98765432103880,
       0x8fedcba98765432104340,
       0x7fedcba98765432104442,
       0x7fedcba98765431204444,
       0x7fedcba98765413204448,
       0x2fedcba98765432104481,
       0x7fecdab98765432104842,
       0x7fecdab98765431204844,
       0x7fecdab98765413204848,
       0x2fecdab98765432104881,
       0x1fedcba98765432105880,
       0x1fecdab98765432106480,
       0xfedcba89764532104381] (by decide +kernel)
  · exact via ⟨0,4,[0,0,0,0,0,0,0,2,2,2,2,2,2,0,0,2]⟩
      [] (by decide +kernel)
  · exact via ⟨0,6,[2,2,0,0,1,1,2,4,0,0,2,2,2,2,0,2]⟩
      [] (by decide +kernel)
  · exact via ⟨0,4,[0,0,0,0,0,0,2,0,2,2,2,2,2,0,0,2]⟩
      [] (by decide +kernel)
  · exact via ⟨0,7,[1,2,2,0,0,0,3,2,1,1,5,2,3,2,0,2]⟩
      [] (by decide +kernel)
  · exact via ⟨0,6,[2,2,0,0,1,1,4,2,0,0,4,0,2,2,0,2]⟩
      [] (by decide +kernel)
  · exact via ⟨0,6,[0,2,2,0,1,1,2,4,0,0,2,2,2,2,0,2]⟩
      [] (by decide +kernel)
  · exact via ⟨0,4,[1,1,0,0,0,0,1,1,0,0,1,1,2,2,2,2]⟩
      [] (by decide +kernel)
  · exact via ⟨0,6,[2,2,0,0,1,1,2,4,0,0,2,2,2,0,2,2]⟩
      [] (by decide +kernel)
  · exact via ⟨0,6,[2,1,1,0,0,0,3,1,1,1,4,2,2,1,1,2]⟩
      [] (by decide +kernel)
  · exact via ⟨0,5,[0,1,0,0,1,1,2,3,0,0,2,1,1,2,2,2]⟩
      [] (by decide +kernel)
  · exact via ⟨3,3,[5,5,4,4,0,3,1,0,0,8,6,5,5,5,4,0]⟩
      [0x7fedcba98765432101340,
       0x7fedc7654ba9832101430,
       0x6fedcba98765432101484,
       0x6fedcba98765423101488,
       0x6fedc7654ba9832101844,
       0x6fedc7654ba9823101848,
       0x5fedcba98765432102481,
       0x4fedcba98765432102484,
       0x4fedcba98765423102488,
       0x5fedc7654ba9832102841,
       0x4fedc7654ba9832102844,
       0x4fedc7654ba9823102848,
       0x3fedcba98765432102881,
       0x2fedcba98765432104481,
       0xffcedba98675432014482,
       0x1fedcba98765432104484,
       0x1fedcba98765423104488,
       0x2fedc7654ba9832104841,
       0xffced6754ba9832014842,
       0x1fedc7654ba9832104844,
       0x1fedc7654ba9823104848,
       0xfedcba98765432106480,
       0xfedc7654ba9832106840] (by decide +kernel)
  · exact via ⟨0,4,[2,0,0,0,0,0,2,0,0,0,2,0,2,2,2,2]⟩
      [] (by decide +kernel)
  · exact via ⟨0,6,[1,1,2,0,1,1,4,2,0,0,2,2,2,2,0,2]⟩
      [] (by decide +kernel)
  · exact via ⟨3,3,[0,7,3,8,0,7,0,4,0,7,0,4,4,3,3,0]⟩
      [] (by decide +kernel)
  · exact via ⟨1,1,[0,2,2,2,0,2,0,1,0,2,0,1,1,2,2,0]⟩
      [0x1fedcba98765432101884,
       0xfedcba98765432101888,
       0x16d2b7f54ca103e983880,
       0x162dbca107f543e985880] (by decide +kernel)
  · exact via ⟨0,6,[2,2,0,0,1,1,4,2,0,0,2,2,2,2,0,2]⟩
      [] (by decide +kernel)
  · exact via ⟨0,6,[2,2,0,0,1,1,4,2,0,0,2,2,2,2,0,2]⟩
      [] (by decide +kernel)
  · exact via ⟨0,6,[2,2,0,0,1,1,4,2,0,0,2,2,2,2,0,2]⟩
      [] (by decide +kernel)
  · exact via ⟨0,6,[1,0,1,2,1,1,2,4,0,0,1,3,2,1,1,2]⟩
      [] (by decide +kernel)
  · exact via ⟨3,3,[5,5,5,3,0,3,0,0,0,8,5,5,5,5,5,0]⟩
      [0x2fedcba98765432101482,
       0x2fedc7654ba9831201844,
       0x1fedcba98765432101882,
       0x1fedc7654ba9831201884,
       0xfedcba98765432101888,
       0x5fecd7654ab9810322488,
       0x5fecdab98765413022848,
       0x1fcde6754ab9832104442,
       0x1fcdeab98675431204444,
       0xfcde6754ab9832104448,
       0x2fcde6754ab9832104482,
       0x2fcdeab98675431204844] (by decide +kernel)

theorem merge0096
    (h0064 : Frontier rows0064) : Frontier rows0096 := by
  refine extend ?_ links0096
  unfold ext0096
  refine put (fetch h0064 24 rfl) ?_
  refine put (fetch h0064 29 rfl) ?_
  refine put (fetch h0064 30 rfl) ?_
  refine put (fetch h0064 31 rfl) ?_
  exact noItems

end Eight.Table
