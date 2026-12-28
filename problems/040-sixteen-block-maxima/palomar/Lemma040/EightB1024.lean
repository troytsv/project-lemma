module

public import Lemma040.EightTable

@[expose] public section

namespace Eight.Table
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 12000000

def ext1024 : List Pos := [⟨5,[32976,32992,36096,36352,61440,5185,6210,5252,6280]⟩,
  ⟨14,[15,23,225,801,1122,2338,344]⟩,
  ⟨4,[33600,33664,52224,61440,17665,20738,5636]⟩,
  ⟨4,[15,23,225,801,1122,2338]⟩,
  ⟨14,[15,51,197,337,424]⟩,
  ⟨14,[15,51,197,337,616,1556,2626]⟩,
  ⟨14,[15,51,197,337,616,1556,3138]⟩,
  ⟨4,[15,51,197,337,616,1556]⟩,
  ⟨14,[15,51,197,337,616,1602]⟩,
  ⟨14,[15,51,197,337,616,3138]⟩,
  ⟨4,[15,51,197,337,616]⟩,
  ⟨14,[15,51,197,337,1556,1602]⟩]

theorem links1024 : Linked ext1024 rows1024 := by
  unfold rows1024
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, True.intro⟩
  · exact via ⟨0,8,[4,6,2,2,2,2,4,0,0,2,2,2,2,0,0,0]⟩
      [] (by decide +kernel)
  · exact via ⟨0,5,[1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]⟩
      [0x6fedcba98765432100268,
       0x6fedcab98547631200298,
       0x6fedcab95843176200324,
       0x6fedcba95318472600382,
       0x7fedcb9a8765432100468,
       0x7fedcb9a5318472600582,
       0x7fedc9ba8547631200898,
       0x7fedc9ba5843176200924,
       0x2fedc423b98a170650c14,
       0x2fedc243ba19876050c42,
       0x354372691dc08bfae1214,
       0x35437629108dcbafe1242,
       0xfedcba98765432101442,
       0xfedcab98547631201814,
       0x354732691dc08bfae2214,
       0x35473629108dcbafe2242,
       0xfecdba98765432102442,
       0xfecdab98547631202814,
       0x357432691dc08bfae4214,
       0x35743629108dcbafe4242,
       0xfcedba98765432104442,
       0xfcedab98547631204814,
       0x375432691dc08bfae8214,
       0x37543629108dcbafe8242,
       0xcfedba98765432108442,
       0xcfedab98547631208814] (by decide +kernel)
  · exact via ⟨0,5,[1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]⟩
      [0x1fedcab98547631200a42,
       0x1fedca9b8547631200c42,
       0x1fedacb98547631201242,
       0x1fedac9b8547631201442] (by decide +kernel)
  · exact via ⟨0,5,[1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]⟩
      [0xafedcba98765432100268,
       0xbfedcba98547631200298,
       0xbfedcba95843176200324,
       0xafedcba95318472600382,
       0xafedcb9a8765432100468,
       0xbfedcb9a8547631200498,
       0xbfedcb9a5843176200524,
       0xafedcb9a5318472600582,
       0xefedcba98765432100642,
       0xcfedc9ba8547631200898,
       0xcfedc9ba5843176200924,
       0x6fedc432b98a170650a14,
       0x1fedcba98765432100a42,
       0x6fedc423b98a170650c14,
       0x1fedcb9a8765432100c42,
       0xcfed9cba8547631201098,
       0xcfed9cba5843176201124,
       0x6fed4c32b98a170651214,
       0x1fedbca98765432101242,
       0x6fed4c23b98a170651414,
       0x1fedbc9a8765432101442,
       0xfedcba98765432101814,
       0xcfe9dcba8547631202098,
       0xcfe9dcba5843176202124,
       0x6fe4dc32b98a170652214,
       0x1febdca98765432102242,
       0x6fe4dc23b98a170652414,
       0x1febdc9a8765432102442,
       0xfecdba98765432102814,
       0xfecbda98765432103014,
       0xcf9edcba8547631204098,
       0xcf9edcba5843176204124,
       0x6f4edc32b98a170654214,
       0x1fbedca98765432104242,
       0x6f4edc23b98a170654414,
       0x1fbedc9a8765432104442,
       0xfcedba98765432104814,
       0xfcebda98765432105014,
       0xfcbeda98765432106014,
       0xc9fedcba8547631208098,
       0xc9fedcba5843176208124,
       0x64fedc32b98a170658214,
       0x1bfedca98765432108242,
       0x64fedc23b98a170658414,
       0x1bfedc9a8765432108442,
       0xcfedba98765432108814,
       0xcfebda98765432109014,
       0xcfbeda9876543210a014,
       0xcbfeda9876543210c014] (by decide +kernel)
  · exact via ⟨0,5,[1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]⟩
      [0x8fedcba987654321001a8,
       0xefedcba98765432100268,
       0xefedcba98547631200298,
       0xefedcba95843176200324,
       0xefedcba95318472600382,
       0xefedcb9a8765432100468,
       0xefedcb9a8547631200498,
       0xefedcb9a5843176200524,
       0xefedcb9a5318472600582,
       0xfedcba98765432100614,
       0xfedcba98547631200642,
       0xefedc9ba8765432100868,
       0xefedc9ba8547631200898,
       0xefedc9ba5843176200924,
       0xefedc9ba5318472600982,
       0xfedcab98765432100a14,
       0xfedcab98547631200a42,
       0xfedca9b8765432100c14,
       0xfedca9b8547631200c42,
       0xefed9cba8765432101068,
       0xefed9cba8547631201098,
       0xefed9cba5843176201124,
       0xefed9cba5318472601182,
       0xfedacb98765432101214,
       0xfedacb98547631201242,
       0xfedac9b8765432101414,
       0xfedac9b8547631201442,
       0xfeda9cb8765432101814,
       0xfeda9cb8547631201842,
       0xefe9dcba8765432102068,
       0xefe9dcba8547631202098,
       0xefe9dcba5843176202124,
       0xefe9dcba5318472602182,
       0xfeadcb98765432102214,
       0xfeadcb98547631202242,
       0xfeadc9b8765432102414,
       0xfeadc9b8547631202442,
       0xfead9cb8765432102814,
       0xfead9cb8547631202842,
       0xfea9dcb8765432103014,
       0xfea9dcb8547631203042,
       0xef9edcba8765432104068,
       0xef9edcba8547631204098,
       0xef9edcba5843176204124,
       0xef9edcba5318472604182,
       0xfaedcb98765432104214,
       0xfaedcb98547631204242,
       0xfaedc9b8765432104414,
       0xfaedc9b8547631204442,
       0xfaed9cb8765432104814,
       0xfaed9cb8547631204842,
       0xfae9dcb8765432105014,
       0xfae9dcb8547631205042,
       0xfa9edcb8765432106014,
       0xfa9edcb8547631206042,
       0xe9fedcba8765432108068,
       0xe9fedcba8547631208098,
       0xe9fedcba5843176208124,
       0xe9fedcba5318472608182,
       0xafedcb98765432108214,
       0xafedcb98547631208242,
       0xafedc9b8765432108414,
       0xafedc9b8547631208442,
       0xafed9cb8765432108814,
       0xafed9cb8547631208842,
       0xafe9dcb8765432109014,
       0xafe9dcb8547631209042,
       0xaf9edcb876543210a014,
       0xaf9edcb854763120a042,
       0xa9fedcb876543210c014,
       0xa9fedcb854763120c042] (by decide +kernel)
  · exact via ⟨0,8,[6,4,3,2,3,2,2,1,1,2,2,2,0,0,0,0]⟩
      [] (by decide +kernel)
  · exact via ⟨0,6,[4,2,2,1,2,1,2,1,1,2,2,2,0,0,0,0]⟩
      [] (by decide +kernel)
  · exact via ⟨0,8,[6,4,3,2,3,2,2,1,1,2,2,2,0,0,0,0]⟩
      [] (by decide +kernel)
  · exact via ⟨0,8,[6,3,4,2,2,1,3,2,1,2,2,2,0,0,0,0]⟩
      [] (by decide +kernel)
  · exact via ⟨0,8,[6,3,4,2,2,1,3,2,1,2,2,2,0,0,0,0]⟩
      [] (by decide +kernel)
  · exact via ⟨0,6,[4,2,2,1,2,1,2,1,1,2,2,2,0,0,0,0]⟩
      [] (by decide +kernel)
  · exact via ⟨0,6,[4,2,2,1,2,1,2,1,1,2,2,2,0,0,0,0]⟩
      [] (by decide +kernel)
  · exact via ⟨0,6,[4,4,2,2,2,2,2,0,0,2,0,0,2,0,0,0]⟩
      [] (by decide +kernel)
  · exact via ⟨0,4,[2,0,2,0,2,0,0,0,0,2,2,2,2,0,0,0]⟩
      [] (by decide +kernel)
  · exact via ⟨0,4,[1,0,0,0,1,1,1,1,2,1,1,1,1,1,0,2]⟩
      [] (by decide +kernel)
  · exact via ⟨0,8,[2,2,0,0,2,0,2,2,6,0,4,2,2,2,0,4]⟩
      [] (by decide +kernel)
  · exact via ⟨0,4,[2,0,0,0,0,0,0,0,2,0,2,0,2,2,2,2]⟩
      [] (by decide +kernel)
  · exact via ⟨0,5,[1,0,0,0,1,0,1,1,3,0,3,1,2,1,2,2]⟩
      [] (by decide +kernel)
  · exact via ⟨1,1,[6,0,0,0,0,0,0,0,0,0,0,0,6,6,0,0]⟩
      [0x3fedcba98765432101320,
       0x3fedcb87a964532101490,
       0x2fedcba98765432101502,
       0x2fedcba98765431201504,
       0x2fedcba98765413201508,
       0x3fecdab965874321022c0,
       0x3fecd8b764a9532102830,
       0x2fecdab96587432102842,
       0x2fecdab96587431202844,
       0x2fecdab96587413202848,
       0x1fedcba98765432104501,
       0x1fecdab96587432104841,
       0xfedcba98765432105500,
       0xfecdab96587432106840] (by decide +kernel)
  · exact via ⟨0,8,[0,0,0,0,1,2,3,1,2,2,4,3,2,2,2,6]⟩
      [] (by decide +kernel)
  · exact via ⟨0,5,[0,0,2,0,1,1,1,1,3,1,2,1,3,0,0,2]⟩
      [] (by decide +kernel)
  · exact via ⟨3,3,[0,7,8,3,0,7,0,3,0,4,8,0,4,3,3,0]⟩
      [0xfedcba98765432101320,
       0xfedcb87a964532101490,
       0x15cedf7b3a261098541508] (by decide +kernel)
  · exact via ⟨0,5,[1,1,0,0,1,1,4,1,1,1,1,2,2,1,0,2]⟩
      [] (by decide +kernel)
  · exact via ⟨0,6,[0,0,0,0,1,1,2,1,2,1,2,2,2,2,2,4]⟩
      [] (by decide +kernel)
  · exact via ⟨1,1,[0,0,0,0,0,0,0,0,3,0,3,0,3,6,0,6]⟩
      [] (by decide +kernel)
  · exact via ⟨1,1,[0,0,0,0,0,0,6,0,0,0,0,6,6,0,0,6]⟩
      [0x5fedcba98765432101320,
       0x5fedcb87a964532101490,
       0x3fedcba98765432101504,
       0x3fedcba98765423101508,
       0x2fedcba987654321022c0,
       0x2fedc6a584b9732102830,
       0x1fedcba98765432103500,
       0x2fdecba987654321042c0,
       0x2fdec6a584b9732104830,
       0x1fdecba98765432105500,
       0xfedc684a5b7932102503,
       0xfdec684a5b7932104503] (by decide +kernel)
  · exact via ⟨0,5,[2,0,0,0,1,1,3,1,1,1,1,2,3,0,0,2]⟩
      [] (by decide +kernel)
  · exact via ⟨2,2,[6,6,0,0,0,0,0,0,0,3,3,3,9,3,3,0]⟩
      [0xfedcba987654321012c0,
       0xfedcab96587432011320,
       0xfedca65b984732011490,
       0x5fedcab96587431021504,
       0x5fedcab96587413021508,
       0xfedc6a584b9732101830,
       0x5fedcba98765431201844,
       0x5fedcba98765413201848,
       0xbfedcba98765432102501,
       0xbfedcab96587432012842,
       0xbfdecba98765432104501,
       0xbfdecab96587432014842] (by decide +kernel)
  · exact via ⟨0,5,[1,1,0,0,1,1,4,1,1,1,1,2,2,1,0,2]⟩
      [] (by decide +kernel)
  · exact via ⟨0,8,[2,2,0,0,2,2,6,0,2,0,2,4,2,2,0,4]⟩
      [] (by decide +kernel)
  · exact via ⟨0,5,[1,1,0,0,1,1,3,1,1,1,1,2,1,1,1,2]⟩
      [] (by decide +kernel)
  · exact via ⟨0,5,[1,1,1,0,1,1,4,0,1,0,1,3,1,1,1,2]⟩
      [] (by decide +kernel)

theorem merge1024
    (h0160 : Frontier rows0160)
    (h0288 : Frontier rows0288)
    (h0992 : Frontier rows0992) : Frontier rows1024 := by
  refine extend ?_ links1024
  unfold ext1024
  refine put (fetch h0160 9 rfl) ?_
  refine put (fetch h0288 16 rfl) ?_
  refine put (fetch h0288 18 rfl) ?_
  refine put (fetch h0288 19 rfl) ?_
  refine put (fetch h0992 4 rfl) ?_
  refine put (fetch h0992 25 rfl) ?_
  refine put (fetch h0992 26 rfl) ?_
  refine put (fetch h0992 27 rfl) ?_
  refine put (fetch h0992 28 rfl) ?_
  refine put (fetch h0992 29 rfl) ?_
  refine put (fetch h0992 30 rfl) ?_
  refine put (fetch h0992 31 rfl) ?_
  exact noItems

end Eight.Table
