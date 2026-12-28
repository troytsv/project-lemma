module

public import Lemma040.EightTable

@[expose] public section

namespace Eight.Table
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 12000000

def ext0064 : List Pos := [⟨14,[15,23,225,353,408]⟩,
  ⟨14,[15,23,225,353,568]⟩,
  ⟨14,[15,23,225,353,1570,568]⟩,
  ⟨14,[15,23,225,353,1570,600]⟩,
  ⟨14,[15,23,225,353,1570,1572]⟩,
  ⟨14,[15,23,225,353,1570,1604,6180]⟩,
  ⟨4,[15,23,225,353,1570,1604]⟩,
  ⟨14,[15,23,225,353,1570,2104]⟩,
  ⟨14,[15,23,225,353,1570,2594,600]⟩,
  ⟨4,[34432,34560,59392,61440,8707,8709,17417]⟩,
  ⟨4,[15,23,225,353,1570,2594]⟩,
  ⟨14,[15,23,225,353,1570,2596,3138]⟩,
  ⟨14,[33600,33664,52224,61440,17665,5634,5636,6408]⟩,
  ⟨4,[33600,33664,52224,61440,17665,5634,5636]⟩,
  ⟨14,[15,23,225,353,1570,2596,5188]⟩,
  ⟨4,[15,23,225,353,1570,2596]⟩,
  ⟨14,[15,23,225,353,1570,2628,568]⟩,
  ⟨14,[15,23,225,353,1570,2628,1112]⟩,
  ⟨4,[33600,33664,52224,61440,16643,16645,5633]⟩]

theorem links0064 : Linked ext0064 rows0064 := by
  unfold rows0064
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, True.intro⟩
  · exact via ⟨0,6,[1,1,2,0,0,0,0,2,2,4,2,2,2,2,0,2]⟩
      [] (by decide +kernel)
  · exact via ⟨3,3,[0,3,5,5,3,0,8,0,5,0,5,5,0,5,5,5]⟩
      [] (by decide +kernel)
  · exact via ⟨0,6,[0,0,2,0,0,1,1,2,4,2,2,2,2,2,0,2]⟩
      [] (by decide +kernel)
  · exact via ⟨1,1,[0,0,2,0,2,0,0,0,2,2,2,0,2,2,4,2]⟩
      [] (by decide +kernel)
  · exact via ⟨1,1,[0,0,0,0,0,0,0,6,0,6,0,0,6,0,0,6]⟩
      [0xfedcba98765432104503,
       0xfedcab98765432104903] (by decide +kernel)
  · exact via ⟨1,1,[0,0,2,0,0,0,0,0,2,2,2,2,2,4,2,2]⟩
      [0x4fedcba98765432101504,
       0x3fedcba98765432101508,
       0x3fedcba98765342101510,
       0x4fedcab98765432101904,
       0x3fedcab98765432101908,
       0x3fedcab98765342101910,
       0x2fedcba98765432101d00,
       0x11cdef3b8a921540763500,
       0x11cdefb38a921540763900,
       0x492d8bafc71043e655500,
       0x492d8abfc71043e655900,
       0xfedcba98765342104268,
       0xfedcba98765432104270,
       0x92d8bafc71034e65800f,
       0x92d8bafc71043e658017] (by decide +kernel)
  · exact via ⟨0,5,[1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]⟩
      [0x16fedcba98765432100238,
       0x16fedcab98756431200258,
       0x16fedcba94321876500382,
       0x16fedcab94312875600384,
       0x17fedcba98765432100458,
       0x17fedcba94321876500584,
       0x17fedcab98756431200838,
       0x17fedcab94312875600982,
       0xefedc423ba91876050c22,
       0x11fedca9b8765431200c24,
       0x11fedca9b4312876500c42,
       0xefedc243ba19870650c44,
       0xf6542310cbed87a9f1222,
       0x13543b0de768f21ac91224,
       0x13543b0de21ac768f91242,
       0xf6542130cbde879af1244,
       0x14fedbc9a8765432101424,
       0x14fedbc9a4321876501442,
       0x18543dbca21e076f981444,
       0x18543dcba210e769f81822,
       0x14fedb9ca4312875601824,
       0x14fedb9ca8756431201842,
       0xf6524310cbed87a9f2222,
       0x1354b30de768f21ac92224,
       0x1354b30de21ac768f92242,
       0xf6524130cbde879af2244,
       0x14febdc9a8765432102424,
       0x14febdc9a4321876502442,
       0x1854d3bca21e076f982444,
       0x1854d3cba210e769f82822,
       0x14febd9ca4312875602824,
       0x14febd9ca8756431202842,
       0x43ba2ed658f109c73024,
       0x43ba2ed109c658f73042,
       0xf6254310cbed87a9f4222,
       0x135b430de768f21ac94224,
       0x135b430de21ac768f94242,
       0xf6254130cbde879af4244,
       0x14fbedc9a8765432104424,
       0x14fbedc9a4321876504442,
       0x185d43bca21e076f984444,
       0x185d43cba210e769f84822,
       0x14fbed9ca4312875604824,
       0x14fbed9ca8756431204842,
       0x4b3a2ed658f109c75024,
       0x4b3a2ed109c658f75042,
       0x4ba32ed658f109c76024,
       0x4ba32ed109c658f76042,
       0xf2654310cbed87a9f8222,
       0x13b5430de768f21ac98224,
       0x13b5430de21ac768f98242,
       0xf2654130cbde879af8244,
       0x14bfedc9a8765432108424,
       0x14bfedc9a4321876508442,
       0x18d543bca21e076f988444,
       0x18d543cba210e769f88822,
       0x14bfed9ca4312875608824,
       0x14bfed9ca8756431208842,
       0xb43a2ed658f109c79024,
       0xb43a2ed109c658f79042,
       0xb4a32ed658f109c7a024,
       0xb4a32ed109c658f7a042,
       0xba432ed658f109c7c024,
       0xba432ed109c658f7c042] (by decide +kernel)
  · exact via ⟨0,5,[1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]⟩
      [0x19543dcba210e769f80a44,
       0x19543dcab210e769f80c44,
       0x19543cdba210e769f81244,
       0x19543cdab210e769f81444] (by decide +kernel)
  · exact via ⟨0,4,[2,0,2,0,0,2,2,2,2,2,0,0,0,0,0,0]⟩
      [] (by decide +kernel)
  · exact via ⟨0,5,[1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]⟩
      [0xfedcba98765432100384,
       0xfedcb9a8765432100584,
       0xefedcba98765432100644,
       0xfeda9cb8765431200982,
       0x17fedcab94312876500a42,
       0x17fedb9ca4312875600a44,
       0x17fedca9b4312876500c42,
       0x17fedb9ac4312875600c44,
       0xfed9acb8765431201182,
       0x17fedacb94312876501242,
       0x17fed9bca4312875601244,
       0x17fedac9b4312876501442,
       0x17fed9bac4312875601444,
       0xefeda9cb8765431201842,
       0x3432baed658f109c72244,
       0x3432bade658f109c72444,
       0x3432edba658f10c972842,
       0x3432deba658f10c973042,
       0x3423baed658f109c74244,
       0x3423bade658f109c74444,
       0x3423edba658f10c974842,
       0x3423deba658f10c975042,
       0x3243baed658f109c78244,
       0x3243bade658f109c78444,
       0x3243edba658f10c978842,
       0x3243deba658f10c979042] (by decide +kernel)
  · exact via ⟨0,5,[1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]⟩
      [0xcfedcba98765432100238,
       0xdfedcba98765432100258,
       0xcfedcba94321876500382,
       0xdfedcba94321876500384,
       0xcfedcb9a8765432100438,
       0xdfedcb9a8765432100458,
       0xcfedcb9a4321876500582,
       0xdfedcb9a4321876500584,
       0xefedcba98765432100624,
       0xefedcba94321876500642,
       0x10fedcba98765432100644,
       0x11fedcba98765432100838,
       0x11fedcba94321876500982,
       0x14fedcba98765432100a22,
       0x19fedcba98765432100a24,
       0x19fedcba94321876500a42,
       0x3fedcba98765432100a44,
       0x14fedcb9a8765432100c22,
       0x19fedcb9a8765432100c24,
       0x19fedcb9a4321876500c42,
       0x3fedcb9a8765432100c44,
       0x11fedbca98765432101038,
       0x11fedbca94321876501182,
       0x14fedbca98765432101222,
       0x19fedbca98765432101224,
       0x19fedbca94321876501242,
       0x3fedbca98765432101244,
       0x14fedbc9a8765432101422,
       0x19fedbc9a8765432101424,
       0x19fedbc9a4321876501442,
       0x3fedbc9a8765432101444,
       0x2fedcba98765432101822,
       0xfedcba98765432101824,
       0xfedcba94321876501842,
       0x11febdca98765432102038,
       0x11febdca94321876502182,
       0x14febdca98765432102222,
       0x19febdca98765432102224,
       0x19febdca94321876502242,
       0x3febdca98765432102244,
       0x14febdc9a8765432102422,
       0x19febdc9a8765432102424,
       0x19febdc9a4321876502442,
       0x3febdc9a8765432102444,
       0x2fecdba98765432102822,
       0xfecdba98765432102824,
       0xfecdba94321876502842,
       0x2fecbda98765432103022,
       0xfecbda98765432103024,
       0xfecbda94321876503042,
       0x11fbedca98765432104038,
       0x11fbedca94321876504182,
       0x14fbedca98765432104222,
       0x19fbedca98765432104224,
       0x19fbedca94321876504242,
       0x3fbedca98765432104244,
       0x14fbedc9a8765432104422,
       0x19fbedc9a8765432104424,
       0x19fbedc9a4321876504442,
       0x3fbedc9a8765432104444,
       0x2fcedba98765432104822,
       0xfcedba98765432104824,
       0xfcedba94321876504842,
       0x2fcebda98765432105022,
       0xfcebda98765432105024,
       0xfcebda94321876505042,
       0x2fcbeda98765432106022,
       0xfcbeda98765432106024,
       0xfcbeda94321876506042,
       0x11bfedca98765432108038,
       0x11bfedca94321876508182,
       0x14bfedca98765432108222,
       0x19bfedca98765432108224,
       0x19bfedca94321876508242,
       0x3bfedca98765432108244,
       0x14bfedc9a8765432108422,
       0x19bfedc9a8765432108424,
       0x19bfedc9a4321876508442,
       0x3bfedc9a8765432108444,
       0x2cfedba98765432108822,
       0xcfedba98765432108824,
       0xcfedba94321876508842,
       0x2cfebda98765432109022,
       0xcfebda98765432109024,
       0xcfebda94321876509042,
       0x2cfbeda9876543210a022,
       0xcfbeda9876543210a024,
       0xcfbeda9432187650a042,
       0x2cbfeda9876543210c022,
       0xcbfeda9876543210c024,
       0xcbfeda9432187650c042] (by decide +kernel)
  · exact via ⟨0,5,[1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]⟩
      [0xbfedcba98765432100198,
       0xcfedcba98765432100238,
       0xcfedcba98756432100258,
       0xcfedcba94321876500382,
       0xcfedcba94321875600384,
       0xcfedcb9a8765432100438,
       0xcfedcb9a8756432100458,
       0xcfedcb9a4321876500582,
       0xcfedcb9a4321875600584,
       0xfedcba98765432100622,
       0xfedcba98765431200624,
       0xfedcba98756432100642,
       0xfedcba98756431200644,
       0xcfedc9ba8765432100838,
       0xcfedc9ba8756432100858,
       0xcfedc9ba4321876500982,
       0xcfedc9ba4321875600984,
       0xfedcab98765432100a22,
       0xfedcab98765431200a24,
       0xfedcab98756432100a42,
       0xfedcab98756431200a44,
       0xfedca9b8765432100c22,
       0xfedca9b8765431200c24,
       0xfedca9b8756432100c42,
       0xfedca9b8756431200c44,
       0xcfed9cba8765432101038,
       0xcfed9cba8756432101058,
       0xcfed9cba4321876501182,
       0xcfed9cba4321875601184,
       0xfedacb98765432101222,
       0xfedacb98765431201224,
       0xfedacb98756432101242,
       0xfedacb98756431201244,
       0xfedac9b8765432101422,
       0xfedac9b8765431201424,
       0xfedac9b8756432101442,
       0xfedac9b8756431201444,
       0xfeda9cb8765432101822,
       0xfeda9cb8765431201824,
       0xfeda9cb8756432101842,
       0xfeda9cb8756431201844,
       0xcfe9dcba8765432102038,
       0xcfe9dcba8756432102058,
       0xcfe9dcba4321876502182,
       0xcfe9dcba4321875602184,
       0xfeadcb98765432102222,
       0xfeadcb98765431202224,
       0xfeadcb98756432102242,
       0xfeadcb98756431202244,
       0xfeadc9b8765432102422,
       0xfeadc9b8765431202424,
       0xfeadc9b8756432102442,
       0xfeadc9b8756431202444,
       0xfead9cb8765432102822,
       0xfead9cb8765431202824,
       0xfead9cb8756432102842,
       0xfead9cb8756431202844,
       0xfea9dcb8765432103022,
       0xfea9dcb8765431203024,
       0xfea9dcb8756432103042,
       0xfea9dcb8756431203044,
       0xcf9edcba8765432104038,
       0xcf9edcba8756432104058,
       0xcf9edcba4321876504182,
       0xcf9edcba4321875604184,
       0xfaedcb98765432104222,
       0xfaedcb98765431204224,
       0xfaedcb98756432104242,
       0xfaedcb98756431204244,
       0xfaedc9b8765432104422,
       0xfaedc9b8765431204424,
       0xfaedc9b8756432104442,
       0xfaedc9b8756431204444,
       0xfaed9cb8765432104822,
       0xfaed9cb8765431204824,
       0xfaed9cb8756432104842,
       0xfaed9cb8756431204844,
       0xfae9dcb8765432105022,
       0xfae9dcb8765431205024,
       0xfae9dcb8756432105042,
       0xfae9dcb8756431205044,
       0xfa9edcb8765432106022,
       0xfa9edcb8765431206024,
       0xfa9edcb8756432106042,
       0xfa9edcb8756431206044,
       0xc9fedcba8765432108038,
       0xc9fedcba8756432108058,
       0xc9fedcba4321876508182,
       0xc9fedcba4321875608184,
       0xafedcb98765432108222,
       0xafedcb98765431208224,
       0xafedcb98756432108242,
       0xafedcb98756431208244,
       0xafedc9b8765432108422,
       0xafedc9b8765431208424,
       0xafedc9b8756432108442,
       0xafedc9b8756431208444,
       0xafed9cb8765432108822,
       0xafed9cb8765431208824,
       0xafed9cb8756432108842,
       0xafed9cb8756431208844,
       0xafe9dcb8765432109022,
       0xafe9dcb8765431209024,
       0xafe9dcb8756432109042,
       0xafe9dcb8756431209044,
       0xaf9edcb876543210a022,
       0xaf9edcb876543120a024,
       0xaf9edcb875643210a042,
       0xaf9edcb875643120a044,
       0xa9fedcb876543210c022,
       0xa9fedcb876543120c024,
       0xa9fedcb875643210c042,
       0xa9fedcb875643120c044] (by decide +kernel)
  · exact via ⟨0,8,[6,4,4,2,2,2,2,1,1,2,2,2,0,0,0,0]⟩
      [] (by decide +kernel)
  · exact via ⟨0,6,[4,2,2,1,1,2,2,1,1,2,2,2,0,0,0,0]⟩
      [] (by decide +kernel)
  · exact via ⟨0,8,[6,4,4,2,2,2,2,1,1,2,2,2,0,0,0,0]⟩
      [] (by decide +kernel)
  · exact via ⟨0,8,[6,4,4,2,2,2,2,1,1,2,2,2,0,0,0,0]⟩
      [] (by decide +kernel)
  · exact via ⟨0,8,[6,4,4,2,2,2,2,1,1,2,2,2,0,0,0,0]⟩
      [] (by decide +kernel)
  · exact via ⟨0,6,[4,2,2,1,1,2,2,1,1,2,2,2,0,0,0,0]⟩
      [] (by decide +kernel)
  · exact via ⟨0,6,[4,2,2,1,1,2,2,1,1,2,2,2,0,0,0,0]⟩
      [] (by decide +kernel)
  · exact via ⟨0,6,[4,2,2,1,1,2,2,1,1,2,2,2,0,0,0,0]⟩
      [] (by decide +kernel)
  · exact via ⟨0,6,[4,2,2,1,1,2,2,1,1,2,2,2,0,0,0,0]⟩
      [] (by decide +kernel)
  · exact via ⟨0,4,[2,2,2,1,1,2,0,0,0,2,0,0,2,0,0,0]⟩
      [] (by decide +kernel)
  · exact via ⟨0,4,[0,0,0,0,0,0,2,0,2,2,2,2,2,0,0,2]⟩
      [] (by decide +kernel)
  · exact via ⟨0,6,[2,2,0,0,1,1,2,4,0,0,2,2,4,0,0,2]⟩
      [] (by decide +kernel)
  · exact via ⟨0,6,[4,0,0,0,1,1,2,4,0,0,2,2,2,2,0,2]⟩
      [] (by decide +kernel)
  · exact via ⟨0,6,[2,2,0,0,1,1,2,4,0,0,2,2,2,2,0,2]⟩
      [] (by decide +kernel)
  · exact via ⟨0,5,[2,0,0,0,1,1,2,3,0,0,1,2,2,1,1,2]⟩
      [] (by decide +kernel)
  · exact via ⟨1,1,[3,0,0,0,0,0,3,3,0,0,3,3,6,0,0,3]⟩
      [0x4fedcba98765432101340,
       0x4fedcab98675432101380,
       0x4fedc7654ba9832101430,
       0x3fedcba98765432101482,
       0x3fedcba98765431201484,
       0x3fedcba98765413201488,
       0x4fedc6754ab9832101830,
       0x3fedc7654ba9832101842,
       0x3fedc7654ba9831201844,
       0x3fedc7654ba9813201848,
       0x2fedcba98765432102481,
       0x1fedcba98765432102482,
       0x1fedcba98765431202484,
       0x1fedcba98765413202488,
       0x2fedc7654ba9832102841,
       0x1fedc7654ba9832102842,
       0x1fedc7654ba9831202844,
       0x1fedc7654ba9813202848,
       0x2fdecba98765432104481,
       0x1fdecba98765432104482,
       0x1fdecba98765431204484,
       0x1fdecba98765413204488,
       0x2fdec7654ba9832104841,
       0x1fdec7654ba9832104842,
       0x1fdec7654ba9831204844,
       0x1fdec7654ba9813204848,
       0xfedcba98765432106480,
       0xfedc7654ba9832106840] (by decide +kernel)
  · exact via ⟨0,4,[2,2,0,0,0,2,0,0,0,2,2,2,2,0,0,0]⟩
      [] (by decide +kernel)
  · exact via ⟨0,7,[4,0,0,0,1,1,5,2,1,1,2,2,3,2,0,2]⟩
      [] (by decide +kernel)
  · exact via ⟨0,4,[0,0,0,0,2,2,2,2,0,0,0,2,2,0,0,2]⟩
      [] (by decide +kernel)
  · exact via ⟨0,6,[2,2,0,0,0,0,4,0,1,1,2,4,2,2,0,2]⟩
      [] (by decide +kernel)

theorem merge0064
    (h0032 : Frontier rows0032) : Frontier rows0064 := by
  refine extend ?_ links0064
  unfold ext0064
  refine put (fetch h0032 0 rfl) ?_
  refine put (fetch h0032 1 rfl) ?_
  refine put (fetch h0032 2 rfl) ?_
  refine put (fetch h0032 3 rfl) ?_
  refine put (fetch h0032 4 rfl) ?_
  refine put (fetch h0032 7 rfl) ?_
  refine put (fetch h0032 8 rfl) ?_
  refine put (fetch h0032 9 rfl) ?_
  refine put (fetch h0032 10 rfl) ?_
  refine put (fetch h0032 14 rfl) ?_
  refine put (fetch h0032 15 rfl) ?_
  refine put (fetch h0032 19 rfl) ?_
  refine put (fetch h0032 21 rfl) ?_
  refine put (fetch h0032 25 rfl) ?_
  refine put (fetch h0032 26 rfl) ?_
  refine put (fetch h0032 27 rfl) ?_
  refine put (fetch h0032 28 rfl) ?_
  refine put (fetch h0032 29 rfl) ?_
  refine put (fetch h0032 31 rfl) ?_
  exact noItems

end Eight.Table
