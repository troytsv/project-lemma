module

public import Lemma040.EightTable

@[expose] public section

namespace Eight.Table
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 12000000

def ext1376 : List Pos := [⟨9,[15,23,225,801,3137,12545]⟩,
  ⟨15,[32872,32880,35200,36352,61440,6177,10306,18592]⟩,
  ⟨9,[15,51,85,897,3201,12545,50177]⟩,
  ⟨4,[15,51,197,785]⟩,
  ⟨9,[15,51,197,785,1345,14337,51201]⟩,
  ⟨9,[15,51,197,785,1345,14337]⟩,
  ⟨9,[15,51,197,785,1345]⟩,
  ⟨9,[15,51,197,785,3137,12545,50177]⟩,
  ⟨9,[15,51,197,785,3137,12545]⟩,
  ⟨9,[15,51,197,785,3137,28673]⟩,
  ⟨9,[15,51,197,785,3137]⟩,
  ⟨15,[15,51,197,785,7169,1108]⟩,
  ⟨15,[15,51,197,785,7169,1112,9236]⟩,
  ⟨15,[33064,34864,33216,36352,61440,6401,8976,10498]⟩,
  ⟨15,[33064,34864,33216,36352,61440,6401,8976,18690]⟩,
  ⟨5,[33064,34864,33216,36352,61440,6401,8976]⟩,
  ⟨5,[15,51,197,785,7169,1112]⟩,
  ⟨5,[33064,34864,33216,36352,61440,4704,6401,6402]⟩,
  ⟨5,[33064,34864,33216,36352,61440,4704,6401]⟩,
  ⟨5,[15,51,197,785,7169,1346]⟩,
  ⟨15,[15,51,197,785,7169,3092]⟩]

theorem links1376 : Linked ext1376 rows1376 := by
  unfold rows1376
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, True.intro⟩
  · exact via ⟨0,7,[5,2,3,1,2,1,2,2,1,1,2,2,2,0,0,0]⟩
      [] (by decide +kernel)
  · exact via ⟨0,6,[4,2,2,1,2,1,1,1,1,1,2,2,2,0,0,0]⟩
      [] (by decide +kernel)
  · exact via ⟨0,4,[2,0,2,0,2,0,0,0,0,0,2,2,2,2,0,0]⟩
      [] (by decide +kernel)
  · exact via ⟨1,1,[0,0,0,0,0,0,0,0,6,0,0,6,6,0,0,6]⟩
      [0x14fedcba98765432101260,
       0x14fedcba986754321012a0,
       0x14fedcb9a8765432101460,
       0x14fedcb9a86754321014a0,
       0x4b1d650cfa97e82432310,
       0x4b1d65c0fa97e82432510,
       0x4b1d6fa950c78e2432848,
       0x4b1d6fa95c078e2432888,
       0x4bd1650cfa97e82434310,
       0x4bd165c0fa97e82434510,
       0x4bd16fa950c78e2434848,
       0x4bd16fa95c078e2434888] (by decide +kernel)
  · exact via ⟨0,5,[1,1,1,1,0,1,1,1,4,0,0,3,1,1,1,2]⟩
      [] (by decide +kernel)
  · exact via ⟨1,1,[0,0,0,0,0,6,0,0,6,0,0,6,0,0,0,6]⟩
      [0x12fecdba98765432011310,
       0x12fecdb9a8765432011510,
       0x12fecd876ba95342011848,
       0x12fecd876b9a5342011888,
       0x12fedcba98765432102310,
       0x12fedcb9a8765432102510,
       0x12fedc876ba95342102848,
       0x12fedc876b9a5342102888,
       0x13fdecba98765432104310,
       0x13fdecb9a8765432104510,
       0x13fdec876ba95342104848,
       0x13fdec876b9a5342104888,
       0xfedcba98765432104904] (by decide +kernel)
  · exact via ⟨0,5,[1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]⟩
      [0x12fedcba98765432100458,
       0x12fedcba98675432100498,
       0x12fedcba76983254100524,
       0x18210edca9764b385f0542,
       0x18210edca9674b385f0582,
       0x12fedcba67983254100624,
       0x18210edc9a764b385f0642,
       0x18210edc9a674b385f0682,
       0x5fedcba98765432100854,
       0x15210edc76a9384b5f0858,
       0x5fedcba98675432100894,
       0x15210edc769a384b5f0898,
       0x5fedcba76983254100914,
       0x15210edca9764b385f0924,
       0x5fedcba67983254100a14,
       0x15210edc9a764b385f0a24,
       0x5fedbca98765432101054,
       0x15210dec76a9384b5f1058,
       0x5fedbca98675432101094,
       0x15210dec769a384b5f1098,
       0x5fedbca76983254101114,
       0x15210deca9764b385f1124,
       0x5fedbca67983254101214,
       0x15210dec9a764b385f1224,
       0x4fedcba98765432101814,
       0x3fedcba98765432102814,
       0x3fedbca98765432103014,
       0x2210edca9764b385f4414,
       0x210edca9764b385f4814,
       0x210deca9764b385f5014,
       0x2120edca9764b385f8414,
       0x120edca9764b385f8814,
       0x120deca9764b385f9014] (by decide +kernel)
  · exact via ⟨0,5,[1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]⟩
      [0x12fedcba98765432100454,
       0x17fedcba98765432100458,
       0x12fedcba98675432100494,
       0x17fedcba98675432100498,
       0x12fedcba76983254100514,
       0x17fedcba76983254100524,
       0x1afedcba98765432100542,
       0x1afedcba98675432100582,
       0x12fedcba67983254100614,
       0x17fedcba67983254100624,
       0x1afedcba89765432100642,
       0x1afedcba89675432100682,
       0x12fedcab98765432100854,
       0x17fedcab98765432100858,
       0x12fedcab98675432100894,
       0x17fedcab98675432100898,
       0x12fedcab76983254100914,
       0x17fedcab76983254100924,
       0x1afedcab98765432100942,
       0x1afedcab98675432100982,
       0x12fedcab67983254100a14,
       0x17fedcab67983254100a24,
       0x1afedcab89765432100a42,
       0x1afedcab89675432100a82,
       0x1bfedcba98765432100c14,
       0x12fedacb98765432101054,
       0x17fedacb98765432101058,
       0x12fedacb98675432101094,
       0x17fedacb98675432101098,
       0x12fedacb76983254101114,
       0x17fedacb76983254101124,
       0x1afedacb98765432101142,
       0x1afedacb98675432101182,
       0x12fedacb67983254101214,
       0x17fedacb67983254101224,
       0x1afedacb89765432101242,
       0x1afedacb89675432101282,
       0x1bfedbca98765432101414,
       0x1bfedbac98765432101814,
       0xfedcba98765432102414,
       0xfedcab98765432102814,
       0xfedacb98765432103014,
       0xfdecba98765432104414,
       0xfdecab98765432104814,
       0xfdeacb98765432105014,
       0xdfecba98765432108414,
       0xdfecab98765432108814,
       0xdfeacb98765432109014] (by decide +kernel)
  · exact via ⟨0,6,[3,2,2,1,2,1,1,1,1,1,2,1,1,1,1,0]⟩
      [] (by decide +kernel)
  · exact via ⟨0,0,[]⟩
      [0xfedcba98765432100000,
       0xdafedcb98765432108141,
       0xdafedcb98675432108181,
       0xdafedcb89765432108241,
       0xdafedcb89675432108281,
       0x107feb6adc329851408841,
       0x107feb6adc239851408881,
       0x107feb6a32dc5198408901,
       0x107feb6a23dc5198408a01,
       0x107fe6badc329851409041,
       0x107fe6badc239851409081,
       0x107fe6ba32dc5198409101,
       0x107fe6ba23dc5198409201,
       0x107b6feadc32985140a041,
       0x107b6feadc23985140a081,
       0x107b6fea32dc519840a101,
       0x107b6fea23dc519840a201,
       0xb654321fedcba9870a801,
       0xb654231fedcba9870b001,
       0x1076bfeadc32985140c041,
       0x1076bfeadc23985140c081,
       0x1076bfea32dc519840c101,
       0x1076bfea23dc519840c201,
       0xb645321fedcba9870c801,
       0xb645231fedcba9870d001] (by decide +kernel)
  · exact via ⟨0,6,[2,2,2,1,2,1,1,1,1,1,1,1,1,1,1,1]⟩
      [] (by decide +kernel)
  · exact via ⟨0,0,[]⟩
      [0xfedcba98765432100000] (by decide +kernel)
  · exact via ⟨0,0,[]⟩
      [0x4fedcba98765432100000,
       0x11feadcb98765432102141,
       0x11feadcb98675432102181,
       0x11feadcb89765432102241,
       0x11feadcb89675432102281,
       0x14fe9dc8ba547631202441,
       0x14fe9dc8ba457631202481,
       0x14fe9dc854ba3176202501,
       0x14fe9dc845ba3176202601,
       0x14fe9d8cba547631202841,
       0x14fe9d8cba457631202881,
       0x14fe9d8c54ba3176202901,
       0x14fe9d8c45ba3176202a01,
       0xcfe4321dcba9876502c01,
       0x14fe98dcba547631203041,
       0x14fe98dcba457631203081,
       0x14fe98dc54ba3176203101,
       0x14fe98dc45ba3176203201,
       0xcfe4231dcba9876503401,
       0xcfe4213dcba9876503801,
       0x11faedcb98765432104141,
       0x11faedcb98675432104181,
       0x11faedcb89765432104241,
       0x11faedcb89675432104281,
       0x14f9edc8ba547631204441,
       0x14f9edc8ba457631204481,
       0x14f9edc854ba3176204501,
       0x14f9edc845ba3176204601,
       0x14f9ed8cba547631204841,
       0x14f9ed8cba457631204881,
       0x14f9ed8c54ba3176204901,
       0x14f9ed8c45ba3176204a01,
       0xcf4e321dcba9876504c01,
       0x14f9e8dcba547631205041,
       0x14f9e8dcba457631205081,
       0x14f9e8dc54ba3176205101,
       0x14f9e8dc45ba3176205201,
       0xcf4e231dcba9876505401,
       0xcf4e213dcba9876505801,
       0x15fbaedc98765432106041,
       0x15fbaedc98675432106081,
       0x15fbaedc76983254106101,
       0x15fbaedc67983254106201,
       0x2fedcba98765432106401,
       0x2fedcab98765432106801,
       0x2fedacb98765432107001,
       0x11afedcb98765432108141,
       0x11afedcb98675432108181,
       0x11afedcb89765432108241,
       0x11afedcb89675432108281,
       0x149fedc8ba547631208441,
       0x149fedc8ba457631208481,
       0x149fedc854ba3176208501,
       0x149fedc845ba3176208601,
       0x149fed8cba547631208841,
       0x149fed8cba457631208881,
       0x149fed8c54ba3176208901,
       0x149fed8c45ba3176208a01,
       0xc4fe321dcba9876508c01,
       0x149fe8dcba547631209041,
       0x149fe8dcba457631209081,
       0x149fe8dc54ba3176209101,
       0x149fe8dc45ba3176209201,
       0xc4fe231dcba9876509401,
       0xc4fe213dcba9876509801,
       0x15bfaedc9876543210a041,
       0x15bfaedc9867543210a081,
       0x15bfaedc7698325410a101,
       0x15bfaedc6798325410a201,
       0x2efdcba9876543210a401,
       0x2efdcab9876543210a801,
       0x2efdacb9876543210b001,
       0x15bafedc9876543210c041,
       0x15bafedc9867543210c081,
       0x15bafedc7698325410c101,
       0x15bafedc6798325410c201,
       0x2edfcba9876543210c401,
       0x2edfcab9876543210c801,
       0x2edfacb9876543210d001,
       0xfedcba9876543210e001] (by decide +kernel)
  · exact via ⟨0,0,[]⟩
      [0x10fedcba98765432100000,
       0x13fedcba98765432100541,
       0x13fedcba98675432100581,
       0x13fedcba89765432100641,
       0x13fedcba89675432100681,
       0x13fedcab98765432100941,
       0x13fedcab98675432100981,
       0x13fedcab89765432100a41,
       0x13fedcab89675432100a81,
       0x17fedcba98765432100c41,
       0x17fedcba98675432100c81,
       0x17fedcba76983254100d01,
       0x17fedcba67983254100e01,
       0x13fedacb98765432101141,
       0x13fedacb98675432101181,
       0x13fedacb89765432101241,
       0x13fedacb89675432101281,
       0x17fedbca98765432101441,
       0x17fedbca98675432101481,
       0x17fedbca76983254101501,
       0x17fedbca67983254101601,
       0x17fedbac98765432101841,
       0x17fedbac98675432101881,
       0x17fedbac76983254101901,
       0x17fedbac67983254101a01,
       0xfedcba98765432101c01,
       0x13feadcb98765432102141,
       0x13feadcb98675432102181,
       0x13feadcb89765432102241,
       0x13feadcb89675432102281,
       0x17febdca98765432102441,
       0x17febdca98675432102481,
       0x17febdca76983254102501,
       0x17febdca67983254102601,
       0x17febdac98765432102841,
       0x17febdac98675432102881,
       0x17febdac76983254102901,
       0x17febdac67983254102a01,
       0xfecdba98765432102c01,
       0x17febadc98765432103041,
       0x17febadc98675432103081,
       0x17febadc76983254103101,
       0x17febadc67983254103201,
       0xfecbda98765432103401,
       0xfecbad98765432103801,
       0x13faedcb98765432104141,
       0x13faedcb98675432104181,
       0x13faedcb89765432104241,
       0x13faedcb89675432104281,
       0x17fbedca98765432104441,
       0x17fbedca98675432104481,
       0x17fbedca76983254104501,
       0x17fbedca67983254104601,
       0x17fbedac98765432104841,
       0x17fbedac98675432104881,
       0x17fbedac76983254104901,
       0x17fbedac67983254104a01,
       0xfcedba98765432104c01,
       0x17fbeadc98765432105041,
       0x17fbeadc98675432105081,
       0x17fbeadc76983254105101,
       0x17fbeadc67983254105201,
       0xfcebda98765432105401,
       0xfcebad98765432105801,
       0x17fbaedc98765432106041,
       0x17fbaedc98675432106081,
       0x17fbaedc76983254106101,
       0x17fbaedc67983254106201,
       0xfcbeda98765432106401,
       0xfcbead98765432106801,
       0xfcbaed98765432107001,
       0x13afedcb98765432108141,
       0x13afedcb98675432108181,
       0x13afedcb89765432108241,
       0x13afedcb89675432108281,
       0x17bfedca98765432108441,
       0x17bfedca98675432108481,
       0x17bfedca76983254108501,
       0x17bfedca67983254108601,
       0x17bfedac98765432108841,
       0x17bfedac98675432108881,
       0x17bfedac76983254108901,
       0x17bfedac67983254108a01,
       0xcfedba98765432108c01,
       0x17bfeadc98765432109041,
       0x17bfeadc98675432109081,
       0x17bfeadc76983254109101,
       0x17bfeadc67983254109201,
       0xcfebda98765432109401,
       0xcfebad98765432109801,
       0x17bfaedc9876543210a041,
       0x17bfaedc9867543210a081,
       0x17bfaedc7698325410a101,
       0x17bfaedc6798325410a201,
       0xcfbeda9876543210a401,
       0xcfbead9876543210a801,
       0xcfbaed9876543210b001,
       0x17bafedc9876543210c041,
       0x17bafedc9867543210c081,
       0x17bafedc7698325410c101,
       0x17bafedc6798325410c201,
       0xcbfeda9876543210c401,
       0xcbfead9876543210c801,
       0xcbfaed9876543210d001,
       0xcbafed9876543210e001] (by decide +kernel)
  · exact via ⟨0,6,[4,3,2,1,2,2,1,1,2,2,2,0,0,0,0,0]⟩
      [] (by decide +kernel)
  · exact via ⟨0,7,[5,3,3,1,2,2,2,2,2,2,2,0,0,0,0,0]⟩
      [] (by decide +kernel)
  · exact via ⟨0,6,[4,3,2,1,2,2,1,1,2,2,2,0,0,0,0,0]⟩
      [] (by decide +kernel)
  · exact via ⟨0,6,[4,2,3,1,1,1,2,2,2,2,2,0,0,0,0,0]⟩
      [] (by decide +kernel)
  · exact via ⟨0,6,[4,2,3,1,1,1,2,2,2,2,2,0,0,0,0,0]⟩
      [] (by decide +kernel)
  · exact via ⟨0,7,[5,3,4,2,1,1,2,2,2,2,2,0,0,0,0,0]⟩
      [] (by decide +kernel)
  · exact via ⟨0,5,[3,2,2,1,1,1,1,1,2,2,2,0,0,0,0,0]⟩
      [] (by decide +kernel)
  · exact via ⟨0,6,[4,3,3,2,1,1,1,1,2,2,2,0,0,0,0,0]⟩
      [] (by decide +kernel)
  · exact via ⟨0,5,[3,3,2,1,2,2,1,1,1,1,1,0,0,0,0,0]⟩
      [] (by decide +kernel)
  · exact via ⟨0,6,[4,3,3,1,2,2,2,2,1,1,1,0,0,0,0,0]⟩
      [] (by decide +kernel)
  · exact via ⟨0,7,[5,4,4,2,2,2,2,2,1,1,1,0,0,0,0,0]⟩
      [] (by decide +kernel)
  · exact via ⟨0,5,[3,2,3,1,1,1,2,2,1,1,1,0,0,0,0,0]⟩
      [] (by decide +kernel)
  · exact via ⟨0,5,[3,2,3,1,1,1,2,2,1,1,1,0,0,0,0,0]⟩
      [] (by decide +kernel)
  · exact via ⟨0,6,[4,3,4,2,1,1,2,2,1,1,1,0,0,0,0,0]⟩
      [] (by decide +kernel)
  · exact via ⟨0,5,[3,3,3,2,1,1,1,1,1,1,1,0,0,0,0,0]⟩
      [] (by decide +kernel)
  · exact via ⟨0,6,[4,3,2,1,2,2,1,1,2,2,2,0,0,0,0,0]⟩
      [] (by decide +kernel)
  · exact via ⟨0,5,[3,2,2,1,1,1,1,1,2,2,2,0,0,0,0,0]⟩
      [] (by decide +kernel)
  · exact via ⟨0,5,[3,3,2,1,2,2,1,1,1,1,1,0,0,0,0,0]⟩
      [] (by decide +kernel)

theorem merge1376
    (h0544 : Frontier rows0544)
    (h0672 : Frontier rows0672)
    (h0864 : Frontier rows0864)
    (h1216 : Frontier rows1216)
    (h1280 : Frontier rows1280)
    (h1312 : Frontier rows1312)
    (h1344 : Frontier rows1344) : Frontier rows1376 := by
  refine extend ?_ links1376
  unfold ext1376
  refine put (fetch h0544 6 rfl) ?_
  refine put (fetch h0672 31 rfl) ?_
  refine put (fetch h0864 13 rfl) ?_
  refine put (fetch h1216 0 rfl) ?_
  refine put (fetch h1216 19 rfl) ?_
  refine put (fetch h1216 20 rfl) ?_
  refine put (fetch h1216 21 rfl) ?_
  refine put (fetch h1280 18 rfl) ?_
  refine put (fetch h1280 19 rfl) ?_
  refine put (fetch h1280 21 rfl) ?_
  refine put (fetch h1280 22 rfl) ?_
  refine put (fetch h1280 23 rfl) ?_
  refine put (fetch h1312 30 rfl) ?_
  refine put (fetch h1344 2 rfl) ?_
  refine put (fetch h1344 6 rfl) ?_
  refine put (fetch h1344 10 rfl) ?_
  refine put (fetch h1344 11 rfl) ?_
  refine put (fetch h1344 25 rfl) ?_
  refine put (fetch h1344 29 rfl) ?_
  refine put (fetch h1344 30 rfl) ?_
  refine put (fetch h1344 31 rfl) ?_
  exact noItems

end Eight.Table
