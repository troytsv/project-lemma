module

public import Lemma040.EightTable

@[expose] public section

namespace Eight.Table
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 12000000

def ext0256 : List Pos := []

theorem links0256 : Linked ext0256 rows0256 := by
  unfold rows0256
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, True.intro⟩
  · exact via ⟨0,7,[5,4,4,2,2,3,1,1,2,2,0,0,0,0,0,0]⟩
      [] (by decide +kernel)
  · exact via ⟨0,8,[6,4,4,2,2,4,2,2,2,2,0,0,0,0,0,0]⟩
      [] (by decide +kernel)
  · exact via ⟨0,8,[6,4,4,2,2,4,2,2,2,2,0,0,0,0,0,0]⟩
      [] (by decide +kernel)
  · exact via ⟨0,6,[4,2,2,1,1,4,2,2,2,2,0,0,0,0,0,0]⟩
      [] (by decide +kernel)
  · exact via ⟨0,5,[2,1,0,0,0,0,1,1,3,2,2,1,1,0,2,2]⟩
      [] (by decide +kernel)
  · exact via ⟨0,4,[0,0,0,0,0,0,2,2,2,2,2,0,0,2,0,2]⟩
      [] (by decide +kernel)
  · exact via ⟨0,6,[4,0,0,0,0,0,0,0,2,4,4,2,2,2,2,0]⟩
      [] (by decide +kernel)
  · exact via ⟨1,1,[0,0,0,0,0,0,0,0,6,6,6,0,0,0,0,6]⟩
      [0x2fedcba98765432101902,
       0x2fedcba98765431201904,
       0x2fedcba98765413201908,
       0x2fedcba98765143201910,
       0x2fedcba98761543201920,
       0x1fedcba987654321024c0,
       0xfedcba98765432103900] (by decide +kernel)
  · exact via ⟨0,6,[2,2,4,1,1,2,2,0,4,0,2,2,0,0,0,0]⟩
      [] (by decide +kernel)
  · exact via ⟨0,5,[2,3,2,1,1,2,2,1,1,0,2,1,0,0,0,0]⟩
      [] (by decide +kernel)
  · exact via ⟨0,5,[2,2,3,1,1,2,1,0,1,2,1,2,0,0,0,0]⟩
      [] (by decide +kernel)
  · exact via ⟨0,7,[2,1,4,0,0,3,5,2,2,2,3,2,0,0,0,0]⟩
      [] (by decide +kernel)
  · exact via ⟨0,6,[2,2,4,1,1,2,2,0,2,0,2,2,2,0,0,0]⟩
      [] (by decide +kernel)
  · exact via ⟨0,5,[1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]⟩
      [0xcfedcba98765432100138,
       0xbfedcba98765432100158,
       0xafedcba98765432100258,
       0x9fedcba98765432100382,
       0x5543210dcbae7698f0684,
       0x4fedcba98765432100924,
       0x3fedcba98765432100982,
       0x2fedcba98765432100a24,
       0x1fedcba98765432100a44,
       0x4fedbca98765432101124,
       0x3fedbca98765432101182,
       0x2fedbca98765432101224,
       0x1fedbca98765432101244,
       0xfedcba98765432101824,
       0x4febdca98765432102124,
       0x3febdca98765432102182,
       0x2febdca98765432102224,
       0x1febdca98765432102244,
       0xfecdba98765432102824,
       0xfecbda98765432103024,
       0x4fbedca98765432104124,
       0x3fbedca98765432104182,
       0x2fbedca98765432104224,
       0x1fbedca98765432104244,
       0xfcedba98765432104824,
       0xfcebda98765432105024,
       0xfcbeda98765432106024,
       0x4bfedca98765432108124,
       0x3bfedca98765432108182,
       0x2bfedca98765432108224,
       0x1bfedca98765432108244,
       0xcfedba98765432108824,
       0xcfebda98765432109024,
       0xcfbeda9876543210a024,
       0xcbfeda9876543210c024] (by decide +kernel)
  · exact via ⟨0,6,[2,4,2,1,1,2,2,2,2,0,4,0,0,0,0,0]⟩
      [] (by decide +kernel)
  · exact via ⟨0,7,[5,4,4,2,2,3,1,1,2,2,0,0,0,0,0,0]⟩
      [] (by decide +kernel)
  · exact via ⟨0,8,[6,4,4,2,2,4,2,2,2,2,0,0,0,0,0,0]⟩
      [] (by decide +kernel)
  · exact via ⟨0,6,[4,2,2,1,1,4,2,2,2,2,0,0,0,0,0,0]⟩
      [] (by decide +kernel)
  · exact via ⟨0,6,[4,2,2,1,1,4,2,2,2,2,0,0,0,0,0,0]⟩
      [] (by decide +kernel)
  · exact via ⟨0,6,[4,2,2,1,1,4,2,2,2,2,0,0,0,0,0,0]⟩
      [] (by decide +kernel)
  · exact via ⟨0,6,[4,4,4,2,2,2,2,0,0,0,2,0,0,0,0,0]⟩
      [] (by decide +kernel)
  · exact via ⟨0,4,[0,0,0,0,0,0,2,2,2,2,2,0,2,0,0,2]⟩
      [] (by decide +kernel)
  · exact via ⟨0,5,[1,1,2,0,0,0,0,0,1,3,3,1,2,1,2,1]⟩
      [] (by decide +kernel)
  · exact via ⟨0,4,[0,0,0,0,0,2,2,2,2,2,0,0,0,2,0,2]⟩
      [] (by decide +kernel)
  · exact via ⟨7,7,[0,12,12,12,12,0,13,0,0,0,0,0,18,17,18,6]⟩
      [0xfedcba98765432102260] (by decide +kernel)
  · exact via ⟨1,1,[0,0,0,0,0,0,0,0,6,6,6,0,0,0,0,6]⟩
      [0x3fedcba987654321014c0,
       0x2fedcba98765432101604,
       0x2fedcba98765423101608,
       0x2fedcba98765243101610,
       0x2fedcba98762543101620,
       0x70adc9f8654321be1a01] (by decide +kernel)
  · exact via ⟨0,7,[3,2,2,0,0,5,4,2,3,1,2,2,0,0,0,0]⟩
      [] (by decide +kernel)
  · exact via ⟨0,5,[2,2,1,0,0,2,2,1,3,2,1,2,0,0,0,0]⟩
      [] (by decide +kernel)
  · exact via ⟨0,6,[2,2,2,0,0,4,4,2,2,0,2,2,0,0,0,0]⟩
      [] (by decide +kernel)
  · exact via ⟨0,5,[2,3,2,1,1,1,1,2,2,0,1,2,0,0,0,0]⟩
      [] (by decide +kernel)
  · exact via ⟨0,6,[2,2,4,1,1,2,0,2,2,2,2,2,0,0,0,0]⟩
      [] (by decide +kernel)
  · exact via ⟨0,6,[2,2,0,0,0,1,1,2,4,2,2,0,2,0,2,2]⟩
      [] (by decide +kernel)

theorem merge0256 : Frontier rows0256 := by
  refine extend ?_ links0256
  unfold ext0256
  exact noItems

end Eight.Table
