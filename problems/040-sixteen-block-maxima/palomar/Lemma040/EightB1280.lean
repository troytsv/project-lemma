module

public import Lemma040.EightTable

@[expose] public section

namespace Eight.Table
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 12000000

def ext1280 : List Pos := [⟨15,[32976,32992,51456,36352,61440,6209,6274,10816]⟩,
  ⟨9,[15,23,225,801,3137,12545,50177]⟩,
  ⟨15,[32872,32880,35200,36352,61440,6177,10305,18592]⟩,
  ⟨15,[32872,32880,35200,36352,61440,6177,6210,10400]⟩,
  ⟨15,[15,51,197,785,3137,344]⟩,
  ⟨15,[15,51,197,785,3137,360]⟩,
  ⟨15,[15,51,197,785,3137,834]⟩,
  ⟨15,[15,51,197,785,3137,1300]⟩,
  ⟨15,[15,51,197,785,3137,1316]⟩,
  ⟨15,[15,51,197,785,3137,4184,4418]⟩,
  ⟨15,[33104,34912,49536,36352,61440,16961,18450,6401]⟩,
  ⟨5,[33104,34912,49536,36352,61440,16961,18450]⟩,
  ⟨5,[15,51,197,785,3137,4184]⟩,
  ⟨15,[15,51,197,785,3137,4418,344]⟩,
  ⟨15,[15,51,197,785,3137,4418,360]⟩,
  ⟨15,[15,51,197,785,3137,4418,600]⟩,
  ⟨15,[15,51,197,785,3137,4418,616]⟩,
  ⟨15,[15,51,197,785,3137,4418,1112]⟩,
  ⟨15,[15,51,197,785,3137,4418,1300]⟩,
  ⟨15,[15,51,197,785,3137,4418,1316]⟩,
  ⟨15,[15,51,197,785,3137,4418,1410]⟩,
  ⟨15,[15,51,197,785,3137,4418,1602]⟩,
  ⟨15,[15,51,197,785,3137,4418,1666]⟩,
  ⟨15,[15,51,197,785,3137,4418,4674]⟩,
  ⟨15,[33104,34912,49536,36352,61440,16961,6401,4800]⟩,
  ⟨15,[33104,34912,49536,36352,61440,16961,6401,5312]⟩,
  ⟨15,[33104,34912,49536,36352,61440,16961,6401,10497]⟩,
  ⟨15,[33104,34912,49536,36352,61440,16961,6401,11008]⟩,
  ⟨15,[33104,34912,49536,36352,61440,16961,6401,18449]⟩,
  ⟨15,[33104,34912,49536,36352,61440,16961,6401,18960]⟩,
  ⟨15,[33104,34912,49536,36352,61440,16961,6401,19472]⟩,
  ⟨5,[33104,34912,49536,36352,61440,16961,6401,5320]⟩]

theorem links1280 : Linked ext1280 rows1280 := by
  unfold rows1280
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, True.intro⟩
  · exact via ⟨1,1,[3,0,0,0,0,0,0,0,0,3,0,0,3,3,6,3]⟩
      [0x18fedcba987654321012c0,
       0x18fba9edc6587432101320,
       0x19fedcba987654321014c0,
       0x19fba9edc6587432102320,
       0x1afedcba98765432102901,
       0x1bfedcba98765432102b00,
       0x1afba9edc6587432104441,
       0x1cfedcba98765432104811,
       0xafedcba98765432104812,
       0xafedcba98765431204814,
       0xafedcba98765413204818,
       0x1dfedcba98765432104a10,
       0x1efedcba98765432104c10,
       0x1bfba9edc6587432105440,
       0x1dfba9edc6587432105810,
       0x1efba9edc6587432106810,
       0x1ffedcba987654213014c2,
       0x1ffedcba987654231014c4,
       0x1ffedcba987654321014c8] (by decide +kernel)
  · exact via ⟨0,6,[1,1,0,0,0,2,2,0,2,4,2,2,2,0,2,2]⟩
      [] (by decide +kernel)
  · exact via ⟨0,5,[1,1,0,0,1,1,4,1,1,2,1,1,1,0,2,2]⟩
      [] (by decide +kernel)
  · exact via ⟨0,7,[0,0,0,0,1,1,2,1,2,2,2,3,2,2,3,5]⟩
      [] (by decide +kernel)
  · exact via ⟨0,5,[1,1,0,0,1,0,2,1,1,2,1,1,1,1,4,2]⟩
      [] (by decide +kernel)
  · exact via ⟨1,1,[0,0,0,0,0,0,3,0,3,3,0,3,3,0,3,6]⟩
      [] (by decide +kernel)
  · exact via ⟨1,1,[0,0,0,0,0,0,6,0,0,6,0,0,0,0,6,6]⟩
      [0x4fedcba98765432101320,
       0x3fedcba987654321014c0,
       0x2fedcba98765432101b00,
       0x4fecdba98765432102320,
       0x3fecdba987654321024c0,
       0x2fecdba98765432102b00,
       0x8bfa90d6785ce21434430,
       0x9bfa9c167850d2e434814,
       0x9bfa9c167850de2434818,
       0x1fedcba98765432104c10,
       0x6bf8ec179a60d32545810,
       0x6bfe8c179a60d32546810,
       0xfedcba98765432101903,
       0xfecdba98765432102903] (by decide +kernel)
  · exact via ⟨0,7,[3,5,1,1,2,2,4,0,2,2,0,0,2,2,0,0]⟩
      [] (by decide +kernel)
  · exact via ⟨0,5,[1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]⟩
      [0x15fedcba98765432100158,
       0x16fedcba98765432100168,
       0x17fedcba98765432100258,
       0x18fedcba98765432100268,
       0x19fedcba98765432100458,
       0x1afedcba98765432100514,
       0x1bfedcba98765432100524,
       0x1cfedcba98765432100582,
       0x1dfedcba98765432100642,
       0x1efedcba98765432100682,
       0x19fedcab98765432100858,
       0x1afedcab98765432100914,
       0x1bfedcab98765432100924,
       0x1cfedcab98765432100982,
       0x1dfedcab98765432100a42,
       0x1efedcab98765432100a82,
       0x11fedcba98765432101058,
       0x1ffedcba98765432101242,
       0x73210dca97e5b486f1414,
       0x73210cda97e5b486f1814,
       0x133210dca97e5b486f2058,
       0x13210dca97e5b486f2142,
       0xfedcba98765432102242,
       0x133120dca97e5b486f4058,
       0x13120dca97e5b486f4142,
       0xfdecba98765432104242,
       0x131320dca97e5b486f8058,
       0x11320dca97e5b486f8142,
       0xdfecba98765432108242] (by decide +kernel)
  · exact via ⟨0,5,[1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]⟩
      [0xdfedcba98765432100158,
       0xefedcba98765432100168,
       0xdfedcba89765432100258,
       0xefedcba89765432100268,
       0xffedcba98765432100342,
       0xdfedc98ba547631200458,
       0xefedc98ba547631200498,
       0x10fedcba98765432100514,
       0x11fedcba98765432100524,
       0x10fedc98ba547631200542,
       0x11fedc98ba547631200582,
       0x10fedcba89765432100614,
       0x11fedcba89765432100624,
       0x10fedc98ab547631200642,
       0x11fedc98ab547631200682,
       0xdfedc89ba547631200858,
       0xefedc89ba547631200898,
       0x10fedcab98765432100914,
       0x11fedcab98765432100924,
       0x10fedc89ba547631200942,
       0x11fedc89ba547631200982,
       0x10fedcab89765432100a14,
       0x11fedcab89765432100a24,
       0x10fedc89ab547631200a42,
       0x11fedc89ab547631200a82,
       0xffedc98ba547631200c14,
       0x15fedcba98765432101058,
       0xfedcba98765432101142,
       0xfedcba89765432101242,
       0xfedc98ba547631201414,
       0xfedc89ba547631201814,
       0x15fecdba98765432102058,
       0xfecdba98765432102142,
       0xfecdba89765432102242,
       0xfecd98ba547631202414,
       0xfecd89ba547631202814,
       0x15fcedba98765432104058,
       0xfcedba98765432104142,
       0xfcedba89765432104242,
       0xfced98ba547631204414,
       0xfced89ba547631204814,
       0x15cfedba98765432108058,
       0xcfedba98765432108142,
       0xcfedba89765432108242,
       0xcfed98ba547631208414,
       0xcfed89ba547631208814] (by decide +kernel)
  · exact via ⟨0,6,[5,2,2,1,2,1,2,1,2,1,2,1,1,0,0,0]⟩
      [] (by decide +kernel)
  · exact via ⟨0,7,[3,2,2,1,2,1,2,1,2,1,2,1,1,1,1,1]⟩
      [] (by decide +kernel)
  · exact via ⟨0,0,[]⟩
      [0xfedcba98765432100000] (by decide +kernel)
  · exact via ⟨0,0,[]⟩
      [0x2fedcba98765432100000,
       0xfedcba9876543210e001] (by decide +kernel)
  · exact via ⟨0,6,[4,2,2,1,2,1,2,1,2,1,1,1,1,1,0,0]⟩
      [] (by decide +kernel)
  · exact via ⟨0,7,[4,2,2,1,2,1,2,1,2,1,2,1,2,1,1,0]⟩
      [] (by decide +kernel)
  · exact via ⟨0,0,[]⟩
      [0xfedcba98765432100000] (by decide +kernel)
  · exact via ⟨0,7,[3,2,2,1,2,1,2,1,2,1,2,1,1,1,1,1]⟩
      [] (by decide +kernel)
  · exact via ⟨0,0,[]⟩
      [0xfedcba98765432100000] (by decide +kernel)
  · exact via ⟨0,0,[]⟩
      [0x4fedcba98765432100000,
       0x2fedcba98765432105401,
       0x2fedcab98765432105801,
       0x2fecdba98765432106401,
       0x2fecdab98765432106801,
       0x2efdcba98765432109401,
       0x2efdcab98765432109801,
       0x2efcdba9876543210a401,
       0x2efcdab9876543210a801,
       0xfedcba9876543210c401,
       0xfedcab9876543210c801,
       0xfebadc7698325410d001,
       0xfeabdc7698325410e001] (by decide +kernel)
  · exact via ⟨0,6,[3,2,2,1,2,1,2,1,1,1,1,1,1,1,1,0]⟩
      [] (by decide +kernel)
  · exact via ⟨0,0,[]⟩
      [0xfedcba98765432100000,
       0x8cfedba98765432108501,
       0x8cfedba89765432108601,
       0x8cfedab98765432108901,
       0x8cfedab89765432108a01,
       0x2bfeadc76983254109101,
       0x2bfeadc67983254109201,
       0x2bfea76dc329851409401,
       0x2bfea67dc329851409801,
       0x2bfaedc7698325410a101,
       0x2bfaedc6798325410a201,
       0x2bfae76dc32985140a401,
       0x2bfae67dc32985140a801,
       0x164321fedcba987650b001,
       0x2bafedc7698325410c101,
       0x2bafedc6798325410c201,
       0x2bafe76dc32985140c401,
       0x2bafe67dc32985140c801,
       0x164231fedcba987650d001,
       0x164213fedcba987650e001] (by decide +kernel)
  · exact via ⟨0,0,[]⟩
      [0xcfedcba98765432100000,
       0x8fedcba98765432101501,
       0x8fedcba89765432101601,
       0x8fedcab98765432101901,
       0x8fedcab89765432101a01,
       0x8fecdba98765432102501,
       0x8fecdba89765432102601,
       0x8fecdab98765432102901,
       0x8fecdab89765432102a01,
       0x2fedcba98765432103101,
       0x2fedcba89765432103201,
       0x2fedc98ba547631203401,
       0x2fedc89ba547631203801,
       0x8fcedba98765432104501,
       0x8fcedba89765432104601,
       0x8fcedab98765432104901,
       0x8fcedab89765432104a01,
       0x2fdecba98765432105101,
       0x2fdecba89765432105201,
       0x2fdec98ba547631205401,
       0x2fdec89ba547631205801,
       0x2fdceba98765432106101,
       0x2fdceba89765432106201,
       0x2fdce98ba547631206401,
       0x2fdce89ba547631206801,
       0xfedcba98765432107001,
       0x8cfedba98765432108501,
       0x8cfedba89765432108601,
       0x8cfedab98765432108901,
       0x8cfedab89765432108a01,
       0x2dfecba98765432109101,
       0x2dfecba89765432109201,
       0x2dfec98ba547631209401,
       0x2dfec89ba547631209801,
       0x2dfceba9876543210a101,
       0x2dfceba8976543210a201,
       0x2dfce98ba54763120a401,
       0x2dfce89ba54763120a801,
       0xefdcba9876543210b001,
       0x2dcfeba9876543210c101,
       0x2dcfeba8976543210c201,
       0x2dcfe98ba54763120c401,
       0x2dcfe89ba54763120c801,
       0xedfcba9876543210d001,
       0xedcfba9876543210e001] (by decide +kernel)
  · exact via ⟨0,7,[5,2,3,1,2,1,2,2,1,1,2,2,2,0,0,0]⟩
      [] (by decide +kernel)
  · exact via ⟨0,6,[4,2,2,1,2,1,1,1,1,1,2,2,2,0,0,0]⟩
      [] (by decide +kernel)
  · exact via ⟨0,6,[2,2,2,4,4,0,2,2,0,0,4,0,0,0,0,0]⟩
      [] (by decide +kernel)
  · exact via ⟨0,6,[4,2,2,1,2,1,1,1,1,1,2,2,2,0,0,0]⟩
      [] (by decide +kernel)
  · exact via ⟨0,4,[0,0,0,1,1,2,2,0,1,2,0,1,2,0,0,2]⟩
      [] (by decide +kernel)
  · exact via ⟨0,6,[0,0,0,2,2,4,0,2,2,2,0,2,2,0,0,4]⟩
      [] (by decide +kernel)
  · exact via ⟨0,5,[2,0,0,1,1,1,1,1,3,0,1,2,3,0,0,2]⟩
      [] (by decide +kernel)
  · exact via ⟨0,4,[0,0,0,1,1,2,1,1,1,1,1,1,1,1,0,2]⟩
      [] (by decide +kernel)
  · exact via ⟨0,5,[0,0,0,1,1,1,3,1,3,0,1,2,1,2,0,2]⟩
      [] (by decide +kernel)

theorem merge1280
    (h0512 : Frontier rows0512)
    (h0544 : Frontier rows0544)
    (h0672 : Frontier rows0672)
    (h1216 : Frontier rows1216)
    (h1248 : Frontier rows1248) : Frontier rows1280 := by
  refine extend ?_ links1280
  unfold ext1280
  refine put (fetch h0512 6 rfl) ?_
  refine put (fetch h0544 5 rfl) ?_
  refine put (fetch h0672 8 rfl) ?_
  refine put (fetch h0672 17 rfl) ?_
  refine put (fetch h1216 22 rfl) ?_
  refine put (fetch h1216 23 rfl) ?_
  refine put (fetch h1216 24 rfl) ?_
  refine put (fetch h1216 25 rfl) ?_
  refine put (fetch h1216 26 rfl) ?_
  refine put (fetch h1216 30 rfl) ?_
  refine put (fetch h1248 2 rfl) ?_
  refine put (fetch h1248 11 rfl) ?_
  refine put (fetch h1248 12 rfl) ?_
  refine put (fetch h1248 13 rfl) ?_
  refine put (fetch h1248 14 rfl) ?_
  refine put (fetch h1248 15 rfl) ?_
  refine put (fetch h1248 16 rfl) ?_
  refine put (fetch h1248 17 rfl) ?_
  refine put (fetch h1248 18 rfl) ?_
  refine put (fetch h1248 19 rfl) ?_
  refine put (fetch h1248 20 rfl) ?_
  refine put (fetch h1248 21 rfl) ?_
  refine put (fetch h1248 22 rfl) ?_
  refine put (fetch h1248 23 rfl) ?_
  refine put (fetch h1248 24 rfl) ?_
  refine put (fetch h1248 25 rfl) ?_
  refine put (fetch h1248 26 rfl) ?_
  refine put (fetch h1248 27 rfl) ?_
  refine put (fetch h1248 28 rfl) ?_
  refine put (fetch h1248 29 rfl) ?_
  refine put (fetch h1248 30 rfl) ?_
  refine put (fetch h1248 31 rfl) ?_
  exact noItems

end Eight.Table
