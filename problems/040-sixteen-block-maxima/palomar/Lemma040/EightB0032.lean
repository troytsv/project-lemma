module

public import Lemma040.EightTable

@[expose] public section

namespace Eight.Table
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 12000000

def ext0032 : List Pos := []

theorem links0032 : Linked ext0032 rows0032 := by
  unfold rows0032
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, True.intro⟩
  · exact via ⟨0,8,[6,4,4,2,2,4,4,2,2,0,0,0,0,0,0,0]⟩
      [] (by decide +kernel)
  · exact via ⟨0,4,[2,2,2,2,2,2,0,0,0,2,0,0,0,0,0,0]⟩
      [] (by decide +kernel)
  · exact via ⟨0,6,[4,4,4,2,2,2,0,0,0,2,2,0,0,0,0,0]⟩
      [] (by decide +kernel)
  · exact via ⟨0,4,[2,2,2,2,2,0,2,0,0,2,0,0,0,0,0,0]⟩
      [] (by decide +kernel)
  · exact via ⟨0,4,[2,2,2,1,1,2,0,0,0,2,2,0,0,0,0,0]⟩
      [] (by decide +kernel)
  · exact via ⟨0,6,[4,4,4,2,2,2,0,0,0,2,2,0,0,0,0,0]⟩
      [] (by decide +kernel)
  · exact via ⟨0,6,[2,2,4,1,1,2,2,0,0,4,2,2,0,0,0,0]⟩
      [] (by decide +kernel)
  · exact via ⟨0,6,[2,2,4,1,1,2,2,0,0,2,2,2,2,0,0,0]⟩
      [] (by decide +kernel)
  · exact via ⟨0,5,[1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]⟩
      [0x2fedcba98765432100238,
       0x2fedcba98756431200258,
       0x2fedcba94321876500382,
       0x2fedcba94312875600384,
       0x2fedcb9a8765432100438,
       0x2fedcb9a8756431200458,
       0x2fedcb9a4321876500582,
       0x2fedcb9a4312875600584,
       0x1fedcba98765432100a24,
       0x1fedcba94321876500a42,
       0x1fedcb9a8765432100c24,
       0x1fedcb9a4321876500c42,
       0x1fedbca98765432101224,
       0x1fedbca94321876501242,
       0x1fedbc9a8765432101424,
       0x1fedbc9a4321876501442,
       0xfedcba98765432101824,
       0xfedcba94321876501842,
       0x1febdca98765432102224,
       0x1febdca94321876502242,
       0x1febdc9a8765432102424,
       0x1febdc9a4321876502442,
       0xfecdba98765432102824,
       0xfecdba94321876502842,
       0xfecbda98765432103024,
       0xfecbda94321876503042,
       0x1fbedca98765432104224,
       0x1fbedca94321876504242,
       0x1fbedc9a8765432104424,
       0x1fbedc9a4321876504442,
       0xfcedba98765432104824,
       0xfcedba94321876504842,
       0xfcebda98765432105024,
       0xfcebda94321876505042,
       0xfcbeda98765432106024,
       0xfcbeda94321876506042,
       0x1bfedca98765432108224,
       0x1bfedca94321876508242,
       0x1bfedc9a8765432108424,
       0x1bfedc9a4321876508442,
       0xcfedba98765432108824,
       0xcfedba94321876508842,
       0xcfebda98765432109024,
       0xcfebda94321876509042,
       0xcfbeda9876543210a024,
       0xcfbeda9432187650a042,
       0xcbfeda9876543210c024,
       0xcbfeda9432187650c042] (by decide +kernel)
  · exact via ⟨0,4,[2,2,2,2,2,2,0,0,0,0,0,2,0,0,0,0]⟩
      [] (by decide +kernel)
  · exact via ⟨0,4,[2,2,2,2,2,0,2,0,0,2,0,0,0,0,0,0]⟩
      [] (by decide +kernel)
  · exact via ⟨0,4,[2,0,0,0,0,0,0,0,0,0,2,2,2,2,2,2]⟩
      [] (by decide +kernel)
  · exact via ⟨2,2,[0,0,7,0,7,0,0,0,7,0,0,0,7,0,0,0]⟩
      [] (by decide +kernel)
  · exact via ⟨1,1,[6,0,0,0,0,0,0,0,6,0,0,0,6,0,0,0]⟩
      [] (by decide +kernel)
  · exact via ⟨5,5,[12,0,0,24,6,6,6,0,0,0,12,0,0,0,12,0]⟩
      [0x2fedcba98765432101c01,
       0x2fa987edcb65432104181,
       0x290d21af876543cbe4406,
       0x1fedcba98765432104411,
       0x1fedcba98764532104421,
       0x1fedcba98746532104441,
       0xfedcba98765432101981,
       0x9af870d216543cbe1c06,
       0x90d21af876543cbe4186] (by decide +kernel)
  · exact via ⟨0,5,[1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]⟩
      [0x4fedcba98765432100258,
       0x4fedcba94321876500384,
       0x4fedc432ba91876050c44,
       0x6543210cbed87a9f1244,
       0x6534210cbed87a9f2244,
       0x6354210cbed87a9f4244,
       0x3654210cbed87a9f8244] (by decide +kernel)
  · exact via ⟨0,4,[2,2,2,2,2,0,2,0,0,2,0,0,0,0,0,0]⟩
      [] (by decide +kernel)
  · exact via ⟨0,7,[4,2,1,0,0,5,4,2,2,3,2,1,0,0,0,0]⟩
      [] (by decide +kernel)
  · exact via ⟨0,6,[2,2,4,1,1,2,0,2,2,2,2,2,0,0,0,0]⟩
      [] (by decide +kernel)
  · exact via ⟨0,6,[2,4,2,1,1,2,2,0,0,2,4,2,0,0,0,0]⟩
      [] (by decide +kernel)
  · exact via ⟨0,6,[4,0,0,0,0,0,1,1,4,2,2,2,2,0,2,2]⟩
      [] (by decide +kernel)
  · exact via ⟨0,6,[2,0,0,2,0,0,1,1,4,2,2,2,2,0,2,2]⟩
      [] (by decide +kernel)
  · exact via ⟨0,4,[0,2,2,0,0,0,0,0,2,2,2,0,2,0,2,0]⟩
      [] (by decide +kernel)
  · exact via ⟨2,2,[0,7,0,7,0,0,0,7,0,0,0,7,0,0,0,0]⟩
      [] (by decide +kernel)
  · exact via ⟨2,2,[6,0,0,0,3,3,0,3,6,0,0,0,3,6,6,3]⟩
      [] (by decide +kernel)
  · exact via ⟨1,1,[6,0,0,0,0,0,0,0,0,0,0,0,0,6,6,0]⟩
      [0x4fedcba98765432101901,
       0x3fedcba98765432101908,
       0x3fedcba98765342101910,
       0x3fedcba98763542101920,
       0x4ae08bf9c2154376d3900,
       0x2fedcba98765432104106,
       0x2ae08bf9c2154376d50c0,
       0x1fedcba98765413205108,
       0x1fedcba98765143205110,
       0x1fedcba98761543205120,
       0xfedcba98763542101918,
       0xfedcba98765342101928,
       0xfedcba98765432101930] (by decide +kernel)
  · exact via ⟨0,6,[2,2,4,1,1,2,2,0,0,2,2,2,2,0,0,0]⟩
      [] (by decide +kernel)
  · exact via ⟨0,5,[1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]⟩
      [0xafedcba98765432100258,
       0x9fedcba98765432100382,
       0x9fedcab98765431200384,
       0x8fedcba98765432100584,
       0x14fedcba98765432100644,
       0x8fedcab98765431200982,
       0x14fedcab98765431200a42,
       0x7fedcba98765432100c42,
       0x7fedcab98765431200c44,
       0x15430dbe768f21ca91242,
       0x15430bde768f21ac91244,
       0xfedcba98765432101444,
       0xfedcab98765431201842,
       0x15403dbe768f21ca92242,
       0x15403bde768f21ac92244,
       0xfecdba98765432102444,
       0xfecdab98765431202842,
       0x15043dbe768f21ca94242,
       0x15043bde768f21ac94244,
       0xfcedba98765432104444,
       0xfcedab98765431204842,
       0x10543dbe768f21ca98242,
       0x10543bde768f21ac98244,
       0xcfedba98765432108444,
       0xcfedab98765431208842] (by decide +kernel)
  · exact via ⟨0,6,[4,4,4,2,2,2,0,0,0,2,2,0,0,0,0,0]⟩
      [] (by decide +kernel)
  · exact via ⟨0,4,[2,2,2,2,2,0,2,0,0,0,2,0,0,0,0,0]⟩
      [] (by decide +kernel)
  · exact via ⟨5,5,[0,0,5,7,7,7,0,14,0,9,7,7,9,9,0,9]⟩
      [] (by decide +kernel)
  · exact via ⟨1,1,[2,0,0,0,0,0,0,0,2,2,2,2,2,2,4,4]⟩
      [0x13a03ecbf98765421d1a01,
       0x13a0cb3ef98765421d2601,
       0xfedcba98765432102a01] (by decide +kernel)

theorem merge0032 : Frontier rows0032 := by
  refine extend ?_ links0032
  unfold ext0032
  exact noItems

end Eight.Table
