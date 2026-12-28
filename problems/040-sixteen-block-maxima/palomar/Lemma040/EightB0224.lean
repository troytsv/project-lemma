module

public import Lemma040.EightTable

@[expose] public section

namespace Eight.Table
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 12000000

def ext0224 : List Pos := [⟨4,[15,23,225,353]⟩,
  ⟨15,[15,23,225,353,3585,568]⟩,
  ⟨15,[15,23,225,353,3585,1570]⟩,
  ⟨15,[15,23,225,353,3585,4642,568]⟩,
  ⟨15,[15,23,225,353,3585,4642,600]⟩,
  ⟨15,[15,23,225,353,3585,4642,1080]⟩,
  ⟨15,[15,23,225,353,3585,4642,1572]⟩,
  ⟨15,[15,23,225,353,3585,4642,1604]⟩,
  ⟨15,[15,23,225,353,3585,4642,3106]⟩,
  ⟨15,[15,23,225,353,3585,4642,3108]⟩,
  ⟨15,[15,23,225,353,3585,4642,4644]⟩,
  ⟨5,[32976,32992,36096,36352,61440,5185,6273]⟩,
  ⟨15,[15,23,225,353,3585,4642,5154]⟩,
  ⟨5,[32976,32992,36096,36352,61440,5185,10305]⟩,
  ⟨5,[32976,32992,36096,36352,61440,5185,10369]⟩,
  ⟨5,[32976,32992,36096,36352,61440,5185,5186]⟩,
  ⟨5,[32976,32992,36096,36352,61440,5185,6210]⟩,
  ⟨5,[32976,32992,36096,36352,61440,5185,6274]⟩,
  ⟨5,[32976,32992,36096,36352,61440,5185,9282]⟩,
  ⟨5,[32976,32992,36096,36352,61440,5185,10306]⟩]

theorem links0224 : Linked ext0224 rows0224 := by
  unfold rows0224
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, True.intro⟩
  · exact via ⟨0,5,[1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]⟩
      [0x3fedcba98765432100238,
       0x4fedcba98765432100258,
       0x3fedcba94321876500382,
       0x4fedcba94321876500384,
       0x5fedcba98765432100438,
       0x5fedcba94321876500582,
       0x6fedcba98765432100624,
       0x6fedcba94321876500642,
       0x7fedcba98765432100644,
       0x5fedcab98765432100838,
       0x5fedcab94321876500982,
       0x6fedcab98765432100a24,
       0x6fedcab94321876500a42,
       0x7fedcab98765432100a44,
       0x8fedcba98765432100c22,
       0x9fedcba98765432100c24,
       0x9fedcba94321876500c42,
       0xafedcba98765432101224,
       0xafedcba94321876501242,
       0xb3210edc98ba5476f1244,
       0xcfedcba98765432101422,
       0xd3210edc547698baf1424,
       0xd3210edc98ba5476f1442,
       0xe3210edc98ba5476f1444,
       0xcfedcab98765432101822,
       0xd3210dec547698baf1824,
       0xd3210dec98ba5476f1842,
       0xe3210dec98ba5476f1844,
       0xf3210edc98ba5476f2222,
       0x103210edc547698baf2224,
       0x103210edc98ba5476f2242,
       0x113210edc98ba5476f2244,
       0x123210edc98ba5476f2422,
       0x133210edc547698baf2424,
       0x133210edc98ba5476f2442,
       0x123210dec98ba5476f2822,
       0x133210dec547698baf2824,
       0x133210dec98ba5476f2842,
       0xf3120edc98ba5476f4222,
       0x103120edc547698baf4224,
       0x103120edc98ba5476f4242,
       0x113120edc98ba5476f4244,
       0x123120edc98ba5476f4422,
       0x133120edc547698baf4424,
       0x133120edc98ba5476f4442,
       0x123120dec98ba5476f4822,
       0x133120dec547698baf4824,
       0x133120dec98ba5476f4842,
       0xf1320edc98ba5476f8222,
       0x101320edc547698baf8224,
       0x101320edc98ba5476f8242,
       0x111320edc98ba5476f8244,
       0x121320edc98ba5476f8422,
       0x131320edc547698baf8424,
       0x131320edc98ba5476f8442,
       0x121320dec98ba5476f8822,
       0x131320dec547698baf8824,
       0x131320dec98ba5476f8842] (by decide +kernel)
  · exact via ⟨0,5,[1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]⟩
      [0x2fedcba98765432100238,
       0x2fedcba98756432100258,
       0x2fedcba94321876500382,
       0x2fedcba94321875600384,
       0x2fedcb9a8765432100438,
       0x2fedcb9a8756432100458,
       0x2fedcb9a4321876500582,
       0x2fedcb9a4321875600584,
       0x3fedcba98765432100622,
       0x3fedcba98765431200624,
       0x3fedcba98756432100642,
       0x3fedcba98756431200644,
       0x2fedc9ba8765432100838,
       0x2fedc9ba8756432100858,
       0x2fedc9ba4321876500982,
       0x2fedc9ba4321875600984,
       0x3fedcab98765432100a22,
       0x3fedcab98765431200a24,
       0x3fedcab98756432100a42,
       0x3fedcab98756431200a44,
       0x3fedca9b8765432100c22,
       0x3fedca9b8765431200c24,
       0x3fedca9b8756432100c42,
       0x3fedca9b8756431200c44,
       0xfedcba98765432101222,
       0xfedcba98765431201224,
       0xfedcba98756432101242,
       0xfedcba98756431201244,
       0xfedcb9a8765432101422,
       0xfedcb9a8765431201424,
       0xfedcb9a8756432101442,
       0xfedcb9a8756431201444,
       0xfedc9ba8765432101822,
       0xfedc9ba8765431201824,
       0xfedc9ba8756432101842,
       0xfedc9ba8756431201844,
       0xfecdba98765432102222,
       0xfecdba98765431202224,
       0xfecdba98756432102242,
       0xfecdba98756431202244,
       0xfecdb9a8765432102422,
       0xfecdb9a8765431202424,
       0xfecdb9a8756432102442,
       0xfecdb9a8756431202444,
       0xfecd9ba8765432102822,
       0xfecd9ba8765431202824,
       0xfecd9ba8756432102842,
       0xfecd9ba8756431202844,
       0xfcedba98765432104222,
       0xfcedba98765431204224,
       0xfcedba98756432104242,
       0xfcedba98756431204244,
       0xfcedb9a8765432104422,
       0xfcedb9a8765431204424,
       0xfcedb9a8756432104442,
       0xfcedb9a8756431204444,
       0xfced9ba8765432104822,
       0xfced9ba8765431204824,
       0xfced9ba8756432104842,
       0xfced9ba8756431204844,
       0xcfedba98765432108222,
       0xcfedba98765431208224,
       0xcfedba98756432108242,
       0xcfedba98756431208244,
       0xcfedb9a8765432108422,
       0xcfedb9a8765431208424,
       0xcfedb9a8756432108442,
       0xcfedb9a8756431208444,
       0xcfed9ba8765432108822,
       0xcfed9ba8765431208824,
       0xcfed9ba8756432108842,
       0xcfed9ba8756431208844] (by decide +kernel)
  · exact via ⟨0,6,[5,2,2,1,1,2,2,1,1,2,2,1,1,0,0,0]⟩
      [] (by decide +kernel)
  · exact via ⟨0,7,[3,2,2,1,1,2,2,1,1,2,2,1,1,1,1,1]⟩
      [] (by decide +kernel)
  · exact via ⟨0,0,[]⟩
      [0xfedcba98765432100000] (by decide +kernel)
  · exact via ⟨0,0,[]⟩
      [0x2fedcba98765432100000,
       0xfedcba9876543210e001] (by decide +kernel)
  · exact via ⟨0,6,[4,2,2,1,1,2,2,1,1,2,1,1,1,1,0,0]⟩
      [] (by decide +kernel)
  · exact via ⟨0,7,[4,2,2,1,1,2,2,1,1,2,2,1,2,1,1,0]⟩
      [] (by decide +kernel)
  · exact via ⟨0,0,[]⟩
      [0xfedcba98765432100000] (by decide +kernel)
  · exact via ⟨0,7,[3,2,2,1,1,2,2,1,1,3,1,1,1,1,1,1]⟩
      [] (by decide +kernel)
  · exact via ⟨0,0,[]⟩
      [0xfedcba98765432100000] (by decide +kernel)
  · exact via ⟨0,7,[3,2,2,1,1,2,2,1,1,2,2,1,1,1,1,1]⟩
      [] (by decide +kernel)
  · exact via ⟨0,0,[]⟩
      [0xfedcba98765432100000] (by decide +kernel)
  · exact via ⟨0,0,[]⟩
      [0x6fedcba98765432100000,
       0x4fedcba98765432105401,
       0x4fedcab98765432105801,
       0x4fecdba98765432106401,
       0x4fecdab98765432106801,
       0x4efdcba98765432109401,
       0x4efdcab98765432109801,
       0x4efcdba9876543210a401,
       0x4efcdab9876543210a801,
       0x2fedcba9876543210c201,
       0xfedcba9876543210c401,
       0xfedcab9876543210c801,
       0xfebadc9876543210d001,
       0xfeabdc9876543210e001] (by decide +kernel)
  · exact via ⟨0,6,[3,2,2,1,1,2,2,1,1,1,1,1,1,1,1,0]⟩
      [] (by decide +kernel)
  · exact via ⟨0,0,[]⟩
      [0xfedcba98765432100000,
       0xacfedba98765432108601,
       0xacfedab98765432108a01,
       0xacfeda9b8765432108c01,
       0x2bfeadc98765432109201,
       0x2bfead9c8765432109401,
       0x2bfea9dc8765432109801,
       0x2bfaedc9876543210a201,
       0x2bfaed9c876543210a401,
       0x2bfae9dc876543210a801,
       0xacba9fed876543210b001,
       0x2bafedc9876543210c201,
       0x2bafed9c876543210c401,
       0x2bafe9dc876543210c801,
       0xacab9fed876543210d001,
       0xaca9bfed876543210e001] (by decide +kernel)
  · exact via ⟨0,0,[]⟩
      [0xefedcba98765432100000,
       0xafedcba98765432101601,
       0xafedcab98765432101a01,
       0xafedca9b8765432101c01,
       0xafecdba98765432102601,
       0xafecdab98765432102a01,
       0xafecda9b8765432102c01,
       0x2fedcba98765432103201,
       0x2fedcb9a8765432103401,
       0x2fedc9ba8765432103801,
       0xafcedba98765432104601,
       0xafcedab98765432104a01,
       0xafceda9b8765432104c01,
       0x2fdecba98765432105201,
       0x2fdecb9a8765432105401,
       0x2fdec9ba8765432105801,
       0x2fdceba98765432106201,
       0x2fdceb9a8765432106401,
       0x2fdce9ba8765432106801,
       0xfedcba98765432107001,
       0xacfedba98765432108601,
       0xacfedab98765432108a01,
       0xacfeda9b8765432108c01,
       0x2dfecba98765432109201,
       0x2dfecb9a8765432109401,
       0x2dfec9ba8765432109801,
       0x2dfceba9876543210a201,
       0x2dfceb9a876543210a401,
       0x2dfce9ba876543210a801,
       0xefdcba9876543210b001,
       0x2dcfeba9876543210c201,
       0x2dcfeb9a876543210c401,
       0x2dcfe9ba876543210c801,
       0xedfcba9876543210d001,
       0xedcfba9876543210e001] (by decide +kernel)
  · exact via ⟨0,0,[]⟩
      [0x11fedcba98765432100000,
       0xfedcba98765432100e01,
       0xfedbca98765432101601,
       0xfedbac98765432101a01,
       0xfedba9c8765432101c01,
       0xfebdca98765432102601,
       0xfebdac98765432102a01,
       0xfebda9c8765432102c01,
       0xfebadc98765432103201,
       0xfebad9c8765432103401,
       0xfeba9dc8765432103801,
       0xfbedca98765432104601,
       0xfbedac98765432104a01,
       0xfbeda9c8765432104c01,
       0xfbeadc98765432105201,
       0xfbead9c8765432105401,
       0xfbea9dc8765432105801,
       0xfbaedc98765432106201,
       0xfbaed9c8765432106401,
       0xfbae9dc8765432106801,
       0xfba9edc8765432107001,
       0xbfedca98765432108601,
       0xbfedac98765432108a01,
       0xbfeda9c8765432108c01,
       0xbfeadc98765432109201,
       0xbfead9c8765432109401,
       0xbfea9dc8765432109801,
       0xbfaedc9876543210a201,
       0xbfaed9c876543210a401,
       0xbfae9dc876543210a801,
       0xbfa9edc876543210b001,
       0xbafedc9876543210c201,
       0xbafed9c876543210c401,
       0xbafe9dc876543210c801,
       0xbaf9edc876543210d001,
       0xba9fedc876543210e001] (by decide +kernel)
  · exact via ⟨0,7,[5,4,4,2,2,3,2,2,1,1,0,0,0,0,0,0]⟩
      [] (by decide +kernel)
  · exact via ⟨0,8,[6,4,4,2,2,4,2,2,2,2,0,0,0,0,0,0]⟩
      [] (by decide +kernel)
  · exact via ⟨0,6,[4,2,2,1,1,4,2,2,2,2,0,0,0,0,0,0]⟩
      [] (by decide +kernel)
  · exact via ⟨0,6,[4,2,2,1,1,4,2,2,2,2,0,0,0,0,0,0]⟩
      [] (by decide +kernel)
  · exact via ⟨0,4,[2,2,2,2,2,2,0,0,0,0,2,0,0,0,0,0]⟩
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
  · exact via ⟨0,8,[6,4,4,2,2,4,2,2,2,2,0,0,0,0,0,0]⟩
      [] (by decide +kernel)
  · exact via ⟨0,5,[2,3,2,1,1,2,2,1,1,0,2,1,0,0,0,0]⟩
      [] (by decide +kernel)
  · exact via ⟨0,5,[1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]⟩
      [0x1fedcba98765432100158,
       0xfedcba98765432100982,
       0xfedcba76985431200a44,
       0xfedbca98765432101182,
       0xfedbca76985431201244,
       0xfebdca98765432102182,
       0xfebdca76985431202244,
       0xfbedca98765432104182,
       0xfbedca76985431204244,
       0xbfedca98765432108182,
       0xbfedca76985431208244] (by decide +kernel)

theorem merge0224
    (h0064 : Frontier rows0064)
    (h0096 : Frontier rows0096)
    (h0128 : Frontier rows0128)
    (h0160 : Frontier rows0160)
    (h0192 : Frontier rows0192) : Frontier rows0224 := by
  refine extend ?_ links0224
  unfold ext0224
  refine put (fetch h0064 11 rfl) ?_
  refine put (fetch h0064 12 rfl) ?_
  refine put (fetch h0064 13 rfl) ?_
  refine put (fetch h0064 14 rfl) ?_
  refine put (fetch h0064 15 rfl) ?_
  refine put (fetch h0064 16 rfl) ?_
  refine put (fetch h0064 17 rfl) ?_
  refine put (fetch h0064 18 rfl) ?_
  refine put (fetch h0064 19 rfl) ?_
  refine put (fetch h0064 20 rfl) ?_
  refine put (fetch h0064 21 rfl) ?_
  refine put (fetch h0064 27 rfl) ?_
  refine put (fetch h0064 28 rfl) ?_
  refine put (fetch h0096 11 rfl) ?_
  refine put (fetch h0128 14 rfl) ?_
  refine put (fetch h0160 4 rfl) ?_
  refine put (fetch h0160 22 rfl) ?_
  refine put (fetch h0192 7 rfl) ?_
  refine put (fetch h0192 19 rfl) ?_
  refine put (fetch h0192 31 rfl) ?_
  exact noItems

end Eight.Table
