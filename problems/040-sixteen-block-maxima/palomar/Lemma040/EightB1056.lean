module

public import Lemma040.EightTable

@[expose] public section

namespace Eight.Table
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 12000000

def ext1056 : List Pos := [⟨9,[15,23,225,801,3137,5377,57345]⟩,
  ⟨9,[15,23,225,801,3137,5377]⟩,
  ⟨9,[15,51,85,897,3201,12545,21505]⟩,
  ⟨9,[15,51,195,1793,6401,25089,43009]⟩,
  ⟨4,[15,51,197,337]⟩,
  ⟨15,[15,51,197,337,3585,616]⟩,
  ⟨15,[15,51,197,337,3585,1556]⟩,
  ⟨15,[15,51,197,337,3585,4628,616]⟩,
  ⟨15,[15,51,197,337,3585,4628,664]⟩,
  ⟨15,[15,51,197,337,3585,4628,1176]⟩,
  ⟨15,[15,51,197,337,3585,4628,1602]⟩,
  ⟨15,[15,51,197,337,3585,4628,3092]⟩,
  ⟨15,[15,51,197,337,3585,4628,4674]⟩,
  ⟨15,[15,51,197,337,3585,4628,5140]⟩,
  ⟨15,[33104,33888,35200,36352,61440,6209,9473,5378]⟩,
  ⟨5,[33104,33888,35200,36352,61440,6209,9473]⟩,
  ⟨5,[33104,33888,35200,36352,61440,6209,6210]⟩,
  ⟨5,[33104,33888,35200,36352,61440,6209,5378]⟩,
  ⟨15,[33104,33888,35200,36352,61440,6209,10306,4800]⟩,
  ⟨15,[33104,33888,35200,36352,61440,6209,10306,13568]⟩,
  ⟨15,[33104,33888,35200,36352,61440,6209,10306,17088]⟩,
  ⟨15,[33104,33888,35200,36352,61440,6209,10306,18500]⟩]

theorem links1056 : Linked ext1056 rows1056 := by
  unfold rows1056
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, True.intro⟩
  · exact via ⟨1,1,[2,2,0,0,0,0,0,2,0,2,0,4,2,2,2,2]⟩
      [] (by decide +kernel)
  · exact via ⟨1,1,[2,2,0,2,0,2,0,2,0,0,0,2,2,2,2,0]⟩
      [0xfedcb87a9645321042c4] (by decide +kernel)
  · exact via ⟨1,1,[3,3,0,0,0,0,3,0,0,0,0,3,3,3,0,0]⟩
      [0x14fedcba987654321012c0,
       0x10fedcab96587432011502,
       0x14fedc6a584b9732101830,
       0x14fecdba987654320122c0,
       0x10fecdab96587432102501,
       0x14fecd6a584b9732012830,
       0x15fedcba98765432103500,
       0x16fedcba987654321042c0,
       0x16fedc6a584b9732104830,
       0x17fedcba98765432104844,
       0x17fedcba98765423104848,
       0xfedc684a5b79231042c4,
       0xfedc684a5b79321042c8,
       0xfedcb87a964523104834,
       0xfedcb87a964532104838] (by decide +kernel)
  · exact via ⟨0,5,[1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]⟩
      [0xafedcba98765432100268,
       0xbfedcba98765432100298,
       0xbfedcba97863254100324,
       0xafedcba95318472600382,
       0xcfedcba98765432100498,
       0xcfedcba97863254100524,
       0xdfedcba98765432100642,
       0xcfedcab98765432100898,
       0xcfedcab97863254100924,
       0xdfedcab98765432100a42,
       0xefedcba98765432100c14,
       0xffedcba98765432101242,
       0x10fedcba98765432101414,
       0x123210edc95a7b468f1442,
       0x10fedcab98765432101814,
       0x123210dec95a7b468f1842,
       0x133210edc95a7b468f2214,
       0x143210edc95a7b468f2242,
       0x3210edc95a7b468f2414,
       0x3210dec95a7b468f2814,
       0x133120edc95a7b468f4214,
       0x143120edc95a7b468f4242,
       0x3120edc95a7b468f4414,
       0x3120dec95a7b468f4814,
       0x131320edc95a7b468f8214,
       0x141320edc95a7b468f8242,
       0x1320edc95a7b468f8414,
       0x1320dec95a7b468f8814] (by decide +kernel)
  · exact via ⟨0,5,[1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]⟩
      [0x9fedcba98765432100268,
       0x9fedcba98547631200298,
       0x9fedcba95843176200324,
       0x9fedcba95318472600382,
       0x9fedcb9a8765432100468,
       0x9fedcb9a8547631200498,
       0x9fedcb9a5843176200524,
       0x9fedcb9a5318472600582,
       0xafedcba98765432100614,
       0xafedcba98547631200642,
       0x9fedc9ba8765432100868,
       0x9fedc9ba8547631200898,
       0x9fedc9ba5843176200924,
       0x9fedc9ba5318472600982,
       0xafedcab98765432100a14,
       0xafedcab98547631200a42,
       0xafedca9b8765432100c14,
       0xafedca9b8547631200c42,
       0xfedcba98765432101214,
       0xfedcba98547631201242,
       0xfedcb9a8765432101414,
       0xfedcb9a8547631201442,
       0xfedc9ba8765432101814,
       0xfedc9ba8547631201842,
       0xfecdba98765432102214,
       0xfecdba98547631202242,
       0xfecdb9a8765432102414,
       0xfecdb9a8547631202442,
       0xfecd9ba8765432102814,
       0xfecd9ba8547631202842,
       0xfcedba98765432104214,
       0xfcedba98547631204242,
       0xfcedb9a8765432104414,
       0xfcedb9a8547631204442,
       0xfced9ba8765432104814,
       0xfced9ba8547631204842,
       0xcfedba98765432108214,
       0xcfedba98547631208242,
       0xcfedb9a8765432108414,
       0xcfedb9a8547631208442,
       0xcfed9ba8765432108814,
       0xcfed9ba8547631208842] (by decide +kernel)
  · exact via ⟨0,6,[4,2,2,1,2,1,2,1,1,2,1,1,1,1,0,0]⟩
      [] (by decide +kernel)
  · exact via ⟨0,7,[3,2,2,1,2,1,2,1,1,2,2,1,1,1,1,1]⟩
      [] (by decide +kernel)
  · exact via ⟨0,0,[]⟩
      [0xfedcba98765432100000] (by decide +kernel)
  · exact via ⟨0,0,[]⟩
      [0x2fedcba98765432100000,
       0xaf654321edcba98705401,
       0xaf654231edcba98705801,
       0xaf645321edcba98706401,
       0xaf645231edcba98706801,
       0xa6f54321edcba98709401,
       0xa6f54231edcba98709801,
       0xa6f45321edcba9870a401,
       0xa6f45231edcba9870a801,
       0xb7654321fedcba980c201,
       0xfedcba9876543210c401,
       0xfedcab9876543210c801,
       0xfebadc9876543210d001,
       0xfeabdc9876543210e001] (by decide +kernel)
  · exact via ⟨0,6,[3,2,2,1,2,1,2,1,1,1,1,1,1,1,1,0]⟩
      [] (by decide +kernel)
  · exact via ⟨0,0,[]⟩
      [0xfedcba98765432100000,
       0xa4fed321cba9876508601,
       0xa4fed231cba9876508a01,
       0xa4fed213cba9876508c01,
       0x2bfeadc98765432109201,
       0x2bfead9c8765432109401,
       0x2bfea9dc8765432109801,
       0x2bfaedc9876543210a201,
       0x2bfaed9c876543210a401,
       0x2bfae9dc876543210a801,
       0xa4321fedcba987650b001,
       0x2bafedc9876543210c201,
       0x2bafed9c876543210c401,
       0x2bafe9dc876543210c801,
       0xa4231fedcba987650d001,
       0xa4213fedcba987650e001] (by decide +kernel)
  · exact via ⟨0,0,[]⟩
      [0x6fedcba98765432100000,
       0xcfed4321cba9876501601,
       0xcfed4231cba9876501a01,
       0xcfed4213cba9876501c01,
       0xcfe4d321cba9876502601,
       0xcfe4d231cba9876502a01,
       0xcfe4d213cba9876502c01,
       0x2fedcba98765432103201,
       0x2fedcb9a8765432103401,
       0x2fedc9ba8765432103801,
       0xcf4ed321cba9876504601,
       0xcf4ed231cba9876504a01,
       0xcf4ed213cba9876504c01,
       0x2fdecba98765432105201,
       0x2fdecb9a8765432105401,
       0x2fdec9ba8765432105801,
       0x2fdceba98765432106201,
       0x2fdceb9a8765432106401,
       0x2fdce9ba8765432106801,
       0xfedcba98765432107001,
       0xc4fed321cba9876508601,
       0xc4fed231cba9876508a01,
       0xc4fed213cba9876508c01,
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
      [0x10fedcba98765432100000,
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
  · exact via ⟨0,6,[4,3,4,2,2,1,2,2,1,1,0,0,0,0,0,0]⟩
      [] (by decide +kernel)
  · exact via ⟨0,6,[4,2,3,1,3,1,2,2,2,2,0,0,0,0,0,0]⟩
      [] (by decide +kernel)
  · exact via ⟨0,7,[5,3,4,2,3,1,2,2,2,2,0,0,0,0,0,0]⟩
      [] (by decide +kernel)
  · exact via ⟨0,8,[6,4,4,2,4,2,2,2,2,2,0,0,0,0,0,0]⟩
      [] (by decide +kernel)
  · exact via ⟨0,6,[4,2,3,1,3,1,2,2,2,2,0,0,0,0,0,0]⟩
      [] (by decide +kernel)
  · exact via ⟨0,7,[5,3,4,2,3,1,2,2,2,2,0,0,0,0,0,0]⟩
      [] (by decide +kernel)
  · exact via ⟨0,8,[6,4,4,2,4,2,2,2,2,2,0,0,0,0,0,0]⟩
      [] (by decide +kernel)
  · exact via ⟨0,7,[5,3,4,2,3,1,2,2,2,2,0,0,0,0,0,0]⟩
      [] (by decide +kernel)
  · exact via ⟨0,6,[4,3,2,1,4,2,1,1,2,2,0,0,0,0,0,0]⟩
      [] (by decide +kernel)
  · exact via ⟨0,6,[4,2,3,1,3,1,2,2,2,2,0,0,0,0,0,0]⟩
      [] (by decide +kernel)
  · exact via ⟨0,6,[4,2,4,2,2,0,4,2,0,0,2,0,0,0,0,0]⟩
      [] (by decide +kernel)
  · exact via ⟨0,7,[3,2,5,2,2,2,3,1,2,0,4,0,0,0,0,0]⟩
      [] (by decide +kernel)
  · exact via ⟨0,6,[4,4,2,2,2,2,2,0,2,0,2,0,0,0,0,0]⟩
      [] (by decide +kernel)
  · exact via ⟨0,7,[5,3,4,2,3,1,2,2,2,2,0,0,0,0,0,0]⟩
      [] (by decide +kernel)
  · exact via ⟨0,8,[6,4,4,2,4,2,2,2,2,2,0,0,0,0,0,0]⟩
      [] (by decide +kernel)
  · exact via ⟨0,7,[5,3,4,2,3,1,2,2,2,2,0,0,0,0,0,0]⟩
      [] (by decide +kernel)
  · exact via ⟨0,7,[5,3,4,2,3,1,2,2,2,2,0,0,0,0,0,0]⟩
      [] (by decide +kernel)
  · exact via ⟨0,6,[4,3,2,1,4,2,1,1,2,2,0,0,0,0,0,0]⟩
      [] (by decide +kernel)
  · exact via ⟨0,6,[4,2,3,1,3,1,2,2,2,2,0,0,0,0,0,0]⟩
      [] (by decide +kernel)

theorem merge1056
    (h0512 : Frontier rows0512)
    (h0544 : Frontier rows0544)
    (h0864 : Frontier rows0864)
    (h0896 : Frontier rows0896)
    (h1024 : Frontier rows1024) : Frontier rows1056 := by
  refine extend ?_ links1056
  unfold ext1056
  refine put (fetch h0512 31 rfl) ?_
  refine put (fetch h0544 0 rfl) ?_
  refine put (fetch h0864 11 rfl) ?_
  refine put (fetch h0896 12 rfl) ?_
  refine put (fetch h1024 4 rfl) ?_
  refine put (fetch h1024 5 rfl) ?_
  refine put (fetch h1024 6 rfl) ?_
  refine put (fetch h1024 7 rfl) ?_
  refine put (fetch h1024 8 rfl) ?_
  refine put (fetch h1024 9 rfl) ?_
  refine put (fetch h1024 10 rfl) ?_
  refine put (fetch h1024 11 rfl) ?_
  refine put (fetch h1024 12 rfl) ?_
  refine put (fetch h1024 13 rfl) ?_
  refine put (fetch h1024 15 rfl) ?_
  refine put (fetch h1024 18 rfl) ?_
  refine put (fetch h1024 25 rfl) ?_
  refine put (fetch h1024 27 rfl) ?_
  refine put (fetch h1024 28 rfl) ?_
  refine put (fetch h1024 29 rfl) ?_
  refine put (fetch h1024 30 rfl) ?_
  refine put (fetch h1024 31 rfl) ?_
  exact noItems

end Eight.Table
