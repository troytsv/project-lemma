module

public import Lemma040.EightTable

@[expose] public section

namespace Eight.Table
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 12000000

def ext0352 : List Pos := [⟨4,[33600,33664,52224,61440,16643,16645,5633,10753]⟩,
  ⟨14,[15,23,225,801,1122,312]⟩,
  ⟨14,[15,23,225,801,1122,344]⟩,
  ⟨14,[15,23,225,801,1122,834]⟩,
  ⟨14,[15,23,225,801,1122,836]⟩,
  ⟨14,[15,23,225,801,1122,898]⟩,
  ⟨14,[15,23,225,801,1122,1080]⟩,
  ⟨4,[15,23,225,801,1122,1316]⟩,
  ⟨4,[33600,33664,52224,61440,17665,5633,10753]⟩,
  ⟨14,[15,23,225,801,1122,1348,6180]⟩,
  ⟨4,[15,23,225,801,1122,1348]⟩,
  ⟨14,[15,23,225,801,1122,1410]⟩,
  ⟨4,[33184,33216,36352,61440,4737,8834,17153]⟩,
  ⟨4,[15,23,225,801,1122,1412]⟩,
  ⟨14,[15,23,225,801,1122,2104]⟩,
  ⟨4,[15,23,225,801,1122,2338]⟩,
  ⟨4,[15,23,225,801,1122,2340]⟩,
  ⟨14,[15,23,225,801,1122,2370,4676]⟩,
  ⟨4,[15,23,225,801,1122,2370]⟩,
  ⟨14,[15,23,225,801,1122,2372,2690]⟩,
  ⟨14,[15,23,225,801,1122,2372,6180]⟩,
  ⟨4,[33184,33216,36352,61440,4737,8834,4868]⟩,
  ⟨4,[15,23,225,801,1122,2372]⟩,
  ⟨14,[15,23,225,801,1122,2434]⟩,
  ⟨4,[15,23,225,801,1122,3108]⟩,
  ⟨4,[15,23,225,801,1122,6178]⟩,
  ⟨14,[15,23,225,801,1122,6180,836]⟩,
  ⟨14,[15,23,225,801,1122,6180,2434]⟩]

theorem links0352 : Linked ext0352 rows0352 := by
  unfold rows0352
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, True.intro⟩
  · exact via ⟨0,5,[1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]⟩
      [0x1afedcba98765432100344,
       0x9fedcba98765432100544,
       0xc432bae1dc0965f870584,
       0x9fedcba89765432100644,
       0xc432baed1c0965f870684,
       0x11fedc97b8a56432010942,
       0x14fedcba98765432100944,
       0x1bfedcba98765432100982,
       0x11fedc978ba56432010a42,
       0x14fedcba89765432100a44,
       0x1bfedcba89765432100a82,
       0x11fed9c7b8a56432011142,
       0x14fedbca98765432101144,
       0x1bfedbca98765432101182,
       0x11fed9c78ba56432011242,
       0x14fedbca89765432101244,
       0x1bfedbca89765432101282,
       0x1543eba21d0c965f872144,
       0x1543eba2d10c965f872244,
       0x154e3ba21d0c965f874144,
       0x154e3ba2d10c965f874244,
       0x15e43ba21d0c965f878144,
       0x15e43ba2d10c965f878244] (by decide +kernel)
  · exact via ⟨0,5,[1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]⟩
      [0x2fedcba98765432100138,
       0x3fedcba98765432100158,
       0x2fedcba89765432100238,
       0x3fedcba89765432100258,
       0x4fedcba98765432100342,
       0x5fedcba98765432100344,
       0x6fedcba98765432100382,
       0x7fedcba98765432100438,
       0x8fedcba98765432100524,
       0xbfedcba98765432100544,
       0xcfedcba98765432100582,
       0xefedcba98765432100584,
       0x8fedcba89765432100624,
       0xbfedcba89765432100644,
       0xcfedcba89765432100682,
       0xefedcba89765432100684,
       0xffedcba98765432100838,
       0x10fedcba98765432100922,
       0x11fedcba98765432100924,
       0x13fedcba98765432100942,
       0x17fedcba98765432100944,
       0x18fedcba98765432100982,
       0x10fedcba89765432100a22,
       0x11fedcba89765432100a24,
       0x13fedcba89765432100a42,
       0x17fedcba89765432100a44,
       0x18fedcba89765432100a82,
       0x19fedcba98765432100c24,
       0xffedbca98765432101038,
       0x10fedbca98765432101122,
       0x11fedbca98765432101124,
       0x13fedbca98765432101142,
       0x17fedbca98765432101144,
       0x18fedbca98765432101182,
       0x10fedbca89765432101222,
       0x11fedbca89765432101224,
       0x13fedbca89765432101242,
       0x17fedbca89765432101244,
       0x18fedbca89765432101282,
       0x19fedbca98765432101424,
       0x1afedcba98765432101822,
       0xfedcba98765432101824,
       0xffebdca98765432102038,
       0x10febdca98765432102122,
       0x11febdca98765432102124,
       0x13febdca98765432102142,
       0x17febdca98765432102144,
       0x18febdca98765432102182,
       0x10febdca89765432102222,
       0x11febdca89765432102224,
       0x13febdca89765432102242,
       0x17febdca89765432102244,
       0x18febdca89765432102282,
       0x19febdca98765432102424,
       0x1afecdba98765432102822,
       0xfecdba98765432102824,
       0x1afecbda98765432103022,
       0xfecbda98765432103024,
       0xffbedca98765432104038,
       0x10fbedca98765432104122,
       0x11fbedca98765432104124,
       0x13fbedca98765432104142,
       0x17fbedca98765432104144,
       0x18fbedca98765432104182,
       0x10fbedca89765432104222,
       0x11fbedca89765432104224,
       0x13fbedca89765432104242,
       0x17fbedca89765432104244,
       0x18fbedca89765432104282,
       0x19fbedca98765432104424,
       0x1afcedba98765432104822,
       0xfcedba98765432104824,
       0x1afcebda98765432105022,
       0xfcebda98765432105024,
       0x1afcbeda98765432106022,
       0xfcbeda98765432106024,
       0xfbfedca98765432108038,
       0x10bfedca98765432108122,
       0x11bfedca98765432108124,
       0x13bfedca98765432108142,
       0x17bfedca98765432108144,
       0x18bfedca98765432108182,
       0x10bfedca89765432108222,
       0x11bfedca89765432108224,
       0x13bfedca89765432108242,
       0x17bfedca89765432108244,
       0x18bfedca89765432108282,
       0x19bfedca98765432108424,
       0x1acfedba98765432108822,
       0xcfedba98765432108824,
       0x1acfebda98765432109022,
       0xcfebda98765432109024,
       0x1acfbeda9876543210a022,
       0xcfbeda9876543210a024,
       0x1acbfeda9876543210c022,
       0xcbfeda9876543210c024] (by decide +kernel)
  · exact via ⟨0,7,[5,4,4,2,2,3,2,2,1,1,0,0,0,0,0,0]⟩
      [] (by decide +kernel)
  · exact via ⟨0,8,[6,4,4,2,2,4,2,2,2,2,0,0,0,0,0,0]⟩
      [] (by decide +kernel)
  · exact via ⟨0,8,[6,4,4,2,2,4,2,2,2,2,0,0,0,0,0,0]⟩
      [] (by decide +kernel)
  · exact via ⟨0,6,[4,2,2,1,1,4,2,2,2,2,0,0,0,0,0,0]⟩
      [] (by decide +kernel)
  · exact via ⟨0,6,[4,2,2,1,1,4,2,2,2,2,0,0,0,0,0,0]⟩
      [] (by decide +kernel)
  · exact via ⟨0,6,[4,2,2,1,1,4,2,2,2,2,0,0,0,0,0,0]⟩
      [] (by decide +kernel)
  · exact via ⟨0,6,[4,2,2,1,1,4,2,2,2,2,0,0,0,0,0,0]⟩
      [] (by decide +kernel)
  · exact via ⟨0,4,[2,2,2,2,2,2,0,0,0,0,2,0,0,0,0,0]⟩
      [] (by decide +kernel)
  · exact via ⟨0,4,[2,2,2,1,1,0,2,0,2,0,2,0,0,0,0,0]⟩
      [] (by decide +kernel)
  · exact via ⟨0,6,[2,2,2,0,0,2,2,2,4,2,4,0,0,0,0,0]⟩
      [] (by decide +kernel)
  · exact via ⟨0,8,[6,4,4,2,2,4,2,2,2,2,0,0,0,0,0,0]⟩
      [] (by decide +kernel)
  · exact via ⟨0,6,[4,2,2,1,1,4,2,2,2,2,0,0,0,0,0,0]⟩
      [] (by decide +kernel)
  · exact via ⟨0,6,[4,2,2,1,1,4,2,2,2,2,0,0,0,0,0,0]⟩
      [] (by decide +kernel)
  · exact via ⟨0,4,[2,2,2,2,2,2,0,0,0,0,2,0,0,0,0,0]⟩
      [] (by decide +kernel)
  · exact via ⟨0,4,[1,1,2,0,0,1,1,2,2,1,1,2,0,0,0,0]⟩
      [] (by decide +kernel)
  · exact via ⟨0,6,[4,2,0,0,0,0,0,0,2,4,2,2,2,2,2,0]⟩
      [] (by decide +kernel)
  · exact via ⟨0,4,[1,0,2,0,0,0,0,0,2,1,1,2,2,1,1,1]⟩
      [] (by decide +kernel)
  · exact via ⟨0,6,[4,2,0,0,0,0,0,0,2,4,2,2,2,2,2,0]⟩
      [] (by decide +kernel)
  · exact via ⟨0,4,[2,0,0,0,0,0,2,2,2,2,0,0,0,0,2,2]⟩
      [] (by decide +kernel)
  · exact via ⟨1,1,[3,3,0,0,0,0,0,0,0,0,0,3,3,3,3,0]⟩
      [] (by decide +kernel)
  · exact via ⟨1,1,[3,0,0,0,0,0,0,0,3,3,0,0,3,3,3,3]⟩
      [0x4fedcba98765432101902,
       0x3fedcba98765432101904,
       0x3fedcba98765423101908,
       0x3fedcba98765243101910,
       0x3fedcba98762543101920,
       0x2fedcba98765432101d00,
       0x4fecdab98765432102502,
       0x3fecdab98765432102504,
       0x3fecdab98765423102508,
       0x3fecdab98765243102510,
       0x3fecdab98762543102520,
       0x2fecdab98765432102d00,
       0x2febadc98765432103500,
       0x2feabcd98765432103900,
       0x1fedcba987654321040c1,
       0x16fedcba98765432104105,
       0x16fedcba98765423104109,
       0x16fedcba98765243104111,
       0x16fedcba98762543104121,
       0xfedcba987654321018c2,
       0xfecdab987654321024c2] (by decide +kernel)
  · exact via ⟨0,5,[1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]⟩
      [0xafedcba98765432100198,
       0x9fedcba987654321001a4,
       0x8fedcba987654321001c4,
       0xafedcba89675432100258,
       0x9fedcba89675432100264,
       0x8fedcba896754321002c4,
       0x8fedcba76985432100344,
       0x8fedcba67895432100384,
       0x7fedcba98765432100438,
       0x1f543210dcbae7689f0464,
       0x1f543210cdabe7689f04a4,
       0x1f543210badce7689f0524,
       0x9fedcb59786a432010584,
       0x1f543210abcde7689f0624,
       0x9fedcb57968a432010644,
       0x6fedcba98765432100984,
       0x6fedcba89675432100a44,
       0x543210dcbae7689f0c24,
       0x6fedbca98765432101184,
       0x6fedbca89675432101244,
       0x543120dcbae7689f1424,
       0x6febdca98765432102184,
       0x6febdca89675432102244,
       0x541320dcbae7689f2424,
       0x6fbedca98765432104184,
       0x6fbedca89675432104244,
       0x514320dcbae7689f4424,
       0x6bfedca98765432108184,
       0x6bfedca89675432108244,
       0x154320dcbae7689f8424] (by decide +kernel)
  · exact via ⟨0,8,[6,4,4,2,2,4,2,2,2,2,0,0,0,0,0,0]⟩
      [] (by decide +kernel)
  · exact via ⟨0,4,[2,2,2,2,2,2,0,0,0,0,2,0,0,0,0,0]⟩
      [] (by decide +kernel)
  · exact via ⟨0,6,[2,2,4,1,1,0,2,2,2,2,2,2,0,0,0,0]⟩
      [] (by decide +kernel)
  · exact via ⟨0,4,[1,2,1,0,0,1,1,2,2,1,1,2,0,0,0,0]⟩
      [] (by decide +kernel)
  · exact via ⟨0,6,[4,2,0,0,0,4,2,2,2,2,2,2,0,0,0,0]⟩
      [] (by decide +kernel)
  · exact via ⟨0,5,[1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]⟩
      [0x4fedcba98765432100198,
       0x4fedcba89675431200258,
       0x3fedcba98765432100438,
       0x30fedcab98765431200864,
       0x30fedcab896754321008a2,
       0x30fedcab76985431200924,
       0x2fedcba98765432100944,
       0x1fedcba98765432100982,
       0x1fedcba67895431200984,
       0x30fedcab67895432100a22,
       0x1fedcba76985432100a42,
       0x1fedcba89675431200a44,
       0x2fedcba89675431200a82,
       0xfedcba98765432100c22,
       0xfedcba89675431200c24,
       0x30fedacb98765431201064,
       0x30fedacb896754321010a2,
       0x30fedacb76985431201124,
       0x2fedbca98765432101144,
       0x1fedbca98765432101182,
       0x1fedbca67895431201184,
       0x30fedacb67895432101222,
       0x1fedbca76985432101242,
       0x1fedbca89675431201244,
       0x2fedbca89675431201282,
       0xfedbca98765432101422,
       0xfedbca89675431201424,
       0x30feadcb98765431202064,
       0x30feadcb896754321020a2,
       0x30feadcb76985431202124,
       0x2febdca98765432102144,
       0x1febdca98765432102182,
       0x1febdca67895431202184,
       0x30feadcb67895432102222,
       0x1febdca76985432102242,
       0x1febdca89675431202244,
       0x2febdca89675431202282,
       0xfebdca98765432102422,
       0xfebdca89675431202424,
       0x30faedcb98765431204064,
       0x30faedcb896754321040a2,
       0x30faedcb76985431204124,
       0x2fbedca98765432104144,
       0x1fbedca98765432104182,
       0x1fbedca67895431204184,
       0x30faedcb67895432104222,
       0x1fbedca76985432104242,
       0x1fbedca89675431204244,
       0x2fbedca89675431204282,
       0xfbedca98765432104422,
       0xfbedca89675431204424,
       0x30afedcb98765431208064,
       0x30afedcb896754321080a2,
       0x30afedcb76985431208124,
       0x2bfedca98765432108144,
       0x1bfedca98765432108182,
       0x1bfedca67895431208184,
       0x30afedcb67895432108222,
       0x1bfedca76985432108242,
       0x1bfedca89675431208244,
       0x2bfedca89675431208282,
       0xbfedca98765432108422,
       0xbfedca89675431208424] (by decide +kernel)
  · exact via ⟨0,7,[5,4,4,2,2,3,2,2,1,1,0,0,0,0,0,0]⟩
      [] (by decide +kernel)
  · exact via ⟨0,8,[6,4,4,2,2,4,2,2,2,2,0,0,0,0,0,0]⟩
      [] (by decide +kernel)

theorem merge0352
    (h0032 : Frontier rows0032)
    (h0224 : Frontier rows0224)
    (h0256 : Frontier rows0256)
    (h0288 : Frontier rows0288)
    (h0320 : Frontier rows0320) : Frontier rows0352 := by
  refine extend ?_ links0352
  unfold ext0352
  refine put (fetch h0032 30 rfl) ?_
  refine put (fetch h0224 23 rfl) ?_
  refine put (fetch h0224 24 rfl) ?_
  refine put (fetch h0224 25 rfl) ?_
  refine put (fetch h0224 26 rfl) ?_
  refine put (fetch h0224 27 rfl) ?_
  refine put (fetch h0224 28 rfl) ?_
  refine put (fetch h0224 31 rfl) ?_
  refine put (fetch h0256 7 rfl) ?_
  refine put (fetch h0256 12 rfl) ?_
  refine put (fetch h0256 13 rfl) ?_
  refine put (fetch h0256 14 rfl) ?_
  refine put (fetch h0288 13 rfl) ?_
  refine put (fetch h0288 14 rfl) ?_
  refine put (fetch h0288 15 rfl) ?_
  refine put (fetch h0288 19 rfl) ?_
  refine put (fetch h0288 30 rfl) ?_
  refine put (fetch h0320 1 rfl) ?_
  refine put (fetch h0320 2 rfl) ?_
  refine put (fetch h0320 10 rfl) ?_
  refine put (fetch h0320 18 rfl) ?_
  refine put (fetch h0320 23 rfl) ?_
  refine put (fetch h0320 24 rfl) ?_
  refine put (fetch h0320 25 rfl) ?_
  refine put (fetch h0320 28 rfl) ?_
  refine put (fetch h0320 29 rfl) ?_
  refine put (fetch h0320 30 rfl) ?_
  refine put (fetch h0320 31 rfl) ?_
  exact noItems

end Eight.Table
