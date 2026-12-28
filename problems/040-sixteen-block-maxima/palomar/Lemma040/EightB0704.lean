module

public import Lemma040.EightTable

@[expose] public section

namespace Eight.Table
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 12000000

def ext0704 : List Pos := [⟨9,[15,23,225,353,3585,12801]⟩,
  ⟨14,[15,23,225,801,1122,1412,2596]⟩,
  ⟨4,[33184,33216,36352,61440,4737,9345,17153]⟩,
  ⟨4,[33184,33216,36352,61440,4737,8834,17153]⟩,
  ⟨14,[15,23,225,801,1346,2690,420]⟩,
  ⟨14,[15,23,225,801,1346,6178,420]⟩,
  ⟨4,[15,23,225,801]⟩,
  ⟨9,[15,23,225,801,1345,14337,51201]⟩,
  ⟨9,[15,23,225,801,1345,14337]⟩,
  ⟨9,[15,23,225,801,1345]⟩,
  ⟨9,[15,23,225,801,3105,28673]⟩,
  ⟨9,[15,23,225,801,3105]⟩,
  ⟨9,[15,23,225,801,3137,12545,50177]⟩,
  ⟨9,[15,23,225,801,3137,12545]⟩,
  ⟨9,[15,23,225,801,3137,28673]⟩,
  ⟨9,[15,23,225,801,3137]⟩,
  ⟨15,[15,23,225,801,7169,1080]⟩,
  ⟨15,[15,23,225,801,7169,1122]⟩,
  ⟨15,[15,23,225,801,7169,1346,9250]⟩,
  ⟨5,[32872,32880,35200,36352,61440,6177,8864,10306]⟩,
  ⟨5,[32872,32880,35200,36352,61440,6177,4800]⟩,
  ⟨5,[32872,32880,35200,36352,61440,6177,8864]⟩,
  ⟨5,[15,23,225,801,7169,1346]⟩,
  ⟨15,[15,23,225,801,7169,3106]⟩,
  ⟨15,[15,23,225,801,7169,9250,1080]⟩,
  ⟨15,[15,23,225,801,7169,9250,1124]⟩,
  ⟨15,[15,23,225,801,7169,9250,2104]⟩,
  ⟨15,[15,23,225,801,7169,9250,2146]⟩,
  ⟨15,[15,23,225,801,7169,9250,2148]⟩,
  ⟨15,[15,23,225,801,7169,9250,3108]⟩,
  ⟨15,[15,23,225,801,7169,9250,6178]⟩,
  ⟨15,[15,23,225,801,7169,9250,6180]⟩,
  ⟨15,[15,23,225,801,7169,9250,9252]⟩,
  ⟨15,[15,23,225,801,7169,9250,10274]⟩,
  ⟨5,[32872,32880,35200,36352,61440,6177,10274,18497]⟩,
  ⟨5,[32872,32880,35200,36352,61440,6177,10305]⟩,
  ⟨15,[32872,32880,35200,36352,61440,6177,6178,10264]⟩,
  ⟨5,[32872,32880,35200,36352,61440,6177,6178,10308]⟩,
  ⟨5,[32872,32880,35200,36352,61440,6177,6178]⟩,
  ⟨5,[32872,32880,35200,36352,61440,6177,10274,6212]⟩,
  ⟨5,[32872,32880,35200,36352,61440,6177,6210]⟩,
  ⟨5,[32844,32880,35200,36352,61440,6209,6210,8896]⟩,
  ⟨5,[32872,32880,35200,36352,61440,6177,10274]⟩,
  ⟨15,[32872,32880,35200,36352,61440,6177,10306,6168]⟩,
  ⟨15,[32872,32880,35200,36352,61440,6177,10306,18456]⟩,
  ⟨15,[32872,32880,35200,36352,61440,6177,10306,18592]⟩]

theorem links0704 : Linked ext0704 rows0704 := by
  unfold rows0704
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, True.intro⟩
  · exact via ⟨1,1,[0,0,0,0,0,6,6,0,0,0,0,6,0,0,0,6]⟩
      [0x13fecdba987564320112c0,
       0x13fecdba97856432011340,
       0x13fecdb9a87564320114c0,
       0x13fecdb9a7856432011540,
       0x2bfedcba98765432101818,
       0x25fedcba98765431201824,
       0x27fedcba98756430121844,
       0x13fedcba987654321022a0,
       0x13fedcba97865432102320,
       0x13fedcb9a87654321024a0,
       0x13fedcb9a7865432102520,
       0x2bfecdba98756432012818,
       0x27fecdba98765430212824,
       0x25fecdba98756431022844,
       0x2cfedcba98765432104818,
       0x24b4d3fa987c5102e64821,
       0x22fcedba98765432014822,
       0x2969d7f5432cb10ae84824,
       0x22fcdeba98756432104841,
       0x24b43dfa9875c1026e4842,
       0x29697df5432bc10a8e4844,
       0x2dfedcba987654321048a0,
       0x2dfecdba987564320148c0,
       0x2dfedcba97865432104920,
       0x2dfecdba97856432014940,
       0x2dfedcb87a965432104a20,
       0x2dfecdb87a956432014a40,
       0x2dfedcb78a965432104c20,
       0x2dfecdb78a956432014c40] (by decide +kernel)
  · exact via ⟨0,5,[1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]⟩
      [0x19fedcba98765432100438,
       0x1afedcba98765432100464,
       0x1afedcba986754321004a4,
       0x1afedcba76985432100524,
       0x13fedcba98765432100542,
       0x15210edca987b4365f0544,
       0x13fedcba98675432100582,
       0x15210edca978b4365f0584,
       0x1afedcba67985432100624,
       0x13fedcba89765432100642,
       0x15210edc9a87b4365f0644,
       0x13fedcba89675432100682,
       0x15210edc9a78b4365f0684,
       0x1bfedcba98765432100838,
       0x1cfedcba98765432100862,
       0x1dfedcba98765432100864,
       0x1cfedcba986754321008a2,
       0x1dfedcba986754321008a4,
       0x1cfedcba76985432100922,
       0x1dfedcba76985432100924,
       0x16210edca987b4365f0942,
       0x16210edca978b4365f0982,
       0x1cfedcba67985432100a22,
       0x1dfedcba67985432100a24,
       0x16210edc9a87b4365f0a42,
       0x16210edc9a78b4365f0a82,
       0x1efedcba98765432100c24,
       0x1bfedbca98765432101038,
       0x1cfedbca98765432101062,
       0x1dfedbca98765432101064,
       0x1cfedbca986754321010a2,
       0x1dfedbca986754321010a4,
       0x1cfedbca76985432101122,
       0x1dfedbca76985432101124,
       0x16210deca987b4365f1142,
       0x16210deca978b4365f1182,
       0x1cfedbca67985432101222,
       0x1dfedbca67985432101224,
       0x16210dec9a87b4365f1242,
       0x16210dec9a78b4365f1282,
       0x1efedbca98765432101424,
       0x1ffedcba98765432101822,
       0x20fedcba98765432101824,
       0x21fedcba98765432102424,
       0x22fedcba98765432102822,
       0x24210edca987b4365f2824,
       0x22fedbca98765432103022,
       0x24210deca987b4365f3024,
       0x27210edca987b4365f4422,
       0x29210edca987b4365f4424,
       0x2b210edca987b4365f4822,
       0x210edca987b4365f4824,
       0x2b210deca987b4365f5022,
       0x210deca987b4365f5024,
       0x27120edca987b4365f8422,
       0x29120edca987b4365f8424,
       0x2b120edca987b4365f8822,
       0x120edca987b4365f8824,
       0x2b120deca987b4365f9022,
       0x120deca987b4365f9024] (by decide +kernel)
  · exact via ⟨0,5,[1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]⟩
      [0x12fedcba98765432100438,
       0x13fedcba98765432100462,
       0x13fedcba98765431200464,
       0x13fedcba986754321004a2,
       0x13fedcba986754312004a4,
       0x13fedcba76985432100522,
       0x13fedcba76985431200524,
       0x18fedcba98765432100542,
       0x18fedcba98765431200544,
       0x18fedcba98675432100582,
       0x18fedcba98675431200584,
       0x13fedcba67985432100622,
       0x13fedcba67985431200624,
       0x18fedcba89765432100642,
       0x18fedcba89765431200644,
       0x18fedcba89675432100682,
       0x18fedcba89675431200684,
       0x12fedcab98765432100838,
       0x13fedcab98765432100862,
       0x13fedcab98765431200864,
       0x13fedcab986754321008a2,
       0x13fedcab986754312008a4,
       0x13fedcab76985432100922,
       0x13fedcab76985431200924,
       0x18fedcab98765432100942,
       0x18fedcab98765431200944,
       0x18fedcab98675432100982,
       0x18fedcab98675431200984,
       0x13fedcab67985432100a22,
       0x13fedcab67985431200a24,
       0x18fedcab89765432100a42,
       0x18fedcab89765431200a44,
       0x18fedcab89675432100a82,
       0x18fedcab89675431200a84,
       0x19fedcba98765432100c22,
       0x19fedcba98765431200c24,
       0x12fedacb98765432101038,
       0x13fedacb98765432101062,
       0x13fedacb98765431201064,
       0x13fedacb986754321010a2,
       0x13fedacb986754312010a4,
       0x13fedacb76985432101122,
       0x13fedacb76985431201124,
       0x18fedacb98765432101142,
       0x18fedacb98765431201144,
       0x18fedacb98675432101182,
       0x18fedacb98675431201184,
       0x13fedacb67985432101222,
       0x13fedacb67985431201224,
       0x18fedacb89765432101242,
       0x18fedacb89765431201244,
       0x18fedacb89675432101282,
       0x18fedacb89675431201284,
       0x19fedbca98765432101422,
       0x19fedbca98765431201424,
       0x19fedbac98765432101822,
       0x19fedbac98765431201824,
       0xfedcba98765432102422,
       0xfedcba98765431202424,
       0xfedcab98765432102822,
       0xfedcab98765431202824,
       0xfedacb98765432103022,
       0xfedacb98765431203024,
       0xfdecba98765432104422,
       0xfdecba98765431204424,
       0xfdecab98765432104822,
       0xfdecab98765431204824,
       0xfdeacb98765432105022,
       0xfdeacb98765431205024,
       0xdfecba98765432108422,
       0xdfecba98765431208424,
       0xdfecab98765432108822,
       0xdfecab98765431208824,
       0xdfeacb98765432109022,
       0xdfeacb98765431209024] (by decide +kernel)
  · exact via ⟨0,6,[3,2,2,1,1,2,1,1,1,1,2,1,1,1,1,0]⟩
      [] (by decide +kernel)
  · exact via ⟨0,0,[]⟩
      [0xfedcba98765432100000,
       0xbafedcb98765432108141,
       0xbafedcb98675432108181,
       0xbafedcb89765432108241,
       0xbafedcb89675432108281,
       0x107feb6adc958432108841,
       0x107feb6adc598432108881,
       0x107feb6a95dc8432108901,
       0x107feb6a59dc8432108a01,
       0x107fe6badc958432109041,
       0x107fe6badc598432109081,
       0x107fe6ba95dc8432109101,
       0x107fe6ba59dc8432109201,
       0x107b6feadc95843210a041,
       0x107b6feadc59843210a081,
       0x107b6fea95dc843210a101,
       0x107b6fea59dc843210a201,
       0xba98765fedcb43210a801,
       0xba98675fedcb43210b001,
       0x1076bfeadc95843210c041,
       0x1076bfeadc59843210c081,
       0x1076bfea95dc843210c101,
       0x1076bfea59dc843210c201,
       0xba89765fedcb43210c801,
       0xba89675fedcb43210d001] (by decide +kernel)
  · exact via ⟨0,6,[2,2,2,1,1,2,1,1,1,1,1,1,1,1,1,1]⟩
      [] (by decide +kernel)
  · exact via ⟨0,0,[]⟩
      [0xfedcba98765432100000] (by decide +kernel)
  · exact via ⟨0,0,[]⟩
      [0x4fedcba98765432100000,
       0xffeadcb98765432102141,
       0xffeadcb98675432102181,
       0xffeadcb89765432102241,
       0xffeadcb89675432102281,
       0x14fe9dc8ba756432102441,
       0x14fe9dc8ba576432102481,
       0x14fe9dc875ba6432102501,
       0x14fe9dc857ba6432102601,
       0x14fe9d8cba756432102841,
       0x14fe9d8cba576432102881,
       0x14fe9d8c75ba6432102901,
       0x14fe9d8c57ba6432102a01,
       0x7fe8765dcba9432102c01,
       0x14fe98dcba756432103041,
       0x14fe98dcba576432103081,
       0x14fe98dc75ba6432103101,
       0x14fe98dc57ba6432103201,
       0x7fe8675dcba9432103401,
       0x7fe8657dcba9432103801,
       0xffaedcb98765432104141,
       0xffaedcb98675432104181,
       0xffaedcb89765432104241,
       0xffaedcb89675432104281,
       0x14f9edc8ba756432104441,
       0x14f9edc8ba576432104481,
       0x14f9edc875ba6432104501,
       0x14f9edc857ba6432104601,
       0x14f9ed8cba756432104841,
       0x14f9ed8cba576432104881,
       0x14f9ed8c75ba6432104901,
       0x14f9ed8c57ba6432104a01,
       0x7f8e765dcba9432104c01,
       0x14f9e8dcba756432105041,
       0x14f9e8dcba576432105081,
       0x14f9e8dc75ba6432105101,
       0x14f9e8dc57ba6432105201,
       0x7f8e675dcba9432105401,
       0x7f8e657dcba9432105801,
       0x11fbaedc98765432106021,
       0x15fbaedc98765432106041,
       0x15fbaedc98675432106081,
       0x15fbaedc76985432106101,
       0x15fbaedc67985432106201,
       0x2fedcba98765432106401,
       0x2fedcab98765432106801,
       0x2fedacb98765432107001,
       0xfafedcb98765432108141,
       0xfafedcb98675432108181,
       0xfafedcb89765432108241,
       0xfafedcb89675432108281,
       0x149fedc8ba756432108441,
       0x149fedc8ba576432108481,
       0x149fedc875ba6432108501,
       0x149fedc857ba6432108601,
       0x149fed8cba756432108841,
       0x149fed8cba576432108881,
       0x149fed8c75ba6432108901,
       0x149fed8c57ba6432108a01,
       0x78fe765dcba9432108c01,
       0x149fe8dcba756432109041,
       0x149fe8dcba576432109081,
       0x149fe8dc75ba6432109101,
       0x149fe8dc57ba6432109201,
       0x78fe675dcba9432109401,
       0x78fe657dcba9432109801,
       0x11bfaedc9876543210a021,
       0x15bfaedc9876543210a041,
       0x15bfaedc9867543210a081,
       0x15bfaedc7698543210a101,
       0x15bfaedc6798543210a201,
       0x2efdcba9876543210a401,
       0x2efdcab9876543210a801,
       0x2efdacb9876543210b001,
       0x11bafedc9876543210c021,
       0x15bafedc9876543210c041,
       0x15bafedc9867543210c081,
       0x15bafedc7698543210c101,
       0x15bafedc6798543210c201,
       0x2edfcba9876543210c401,
       0x2edfcab9876543210c801,
       0x2edfacb9876543210d001,
       0xfedcba9876543210e001] (by decide +kernel)
  · exact via ⟨0,0,[]⟩
      [0xefedcba98765432100000,
       0x11fedcba98765432100541,
       0x11fedcba98675432100581,
       0x11fedcba89765432100641,
       0x11fedcba89675432100681,
       0x11fedcab98765432100941,
       0x11fedcab98675432100981,
       0x11fedcab89765432100a41,
       0x11fedcab89675432100a81,
       0x13fedcba98765432100c21,
       0x17fedcba98765432100c41,
       0x17fedcba98675432100c81,
       0x17fedcba76985432100d01,
       0x17fedcba67985432100e01,
       0x11fedacb98765432101141,
       0x11fedacb98675432101181,
       0x11fedacb89765432101241,
       0x11fedacb89675432101281,
       0x13fedbca98765432101421,
       0x17fedbca98765432101441,
       0x17fedbca98675432101481,
       0x17fedbca76985432101501,
       0x17fedbca67985432101601,
       0x13fedbac98765432101821,
       0x17fedbac98765432101841,
       0x17fedbac98675432101881,
       0x17fedbac76985432101901,
       0x17fedbac67985432101a01,
       0xfedcba98765432101c01,
       0x11feadcb98765432102141,
       0x11feadcb98675432102181,
       0x11feadcb89765432102241,
       0x11feadcb89675432102281,
       0x13febdca98765432102421,
       0x17febdca98765432102441,
       0x17febdca98675432102481,
       0x17febdca76985432102501,
       0x17febdca67985432102601,
       0x13febdac98765432102821,
       0x17febdac98765432102841,
       0x17febdac98675432102881,
       0x17febdac76985432102901,
       0x17febdac67985432102a01,
       0xfecdba98765432102c01,
       0x13febadc98765432103021,
       0x17febadc98765432103041,
       0x17febadc98675432103081,
       0x17febadc76985432103101,
       0x17febadc67985432103201,
       0xfecbda98765432103401,
       0xfecbad98765432103801,
       0x11faedcb98765432104141,
       0x11faedcb98675432104181,
       0x11faedcb89765432104241,
       0x11faedcb89675432104281,
       0x13fbedca98765432104421,
       0x17fbedca98765432104441,
       0x17fbedca98675432104481,
       0x17fbedca76985432104501,
       0x17fbedca67985432104601,
       0x13fbedac98765432104821,
       0x17fbedac98765432104841,
       0x17fbedac98675432104881,
       0x17fbedac76985432104901,
       0x17fbedac67985432104a01,
       0xfcedba98765432104c01,
       0x13fbeadc98765432105021,
       0x17fbeadc98765432105041,
       0x17fbeadc98675432105081,
       0x17fbeadc76985432105101,
       0x17fbeadc67985432105201,
       0xfcebda98765432105401,
       0xfcebad98765432105801,
       0x13fbaedc98765432106021,
       0x17fbaedc98765432106041,
       0x17fbaedc98675432106081,
       0x17fbaedc76985432106101,
       0x17fbaedc67985432106201,
       0xfcbeda98765432106401,
       0xfcbead98765432106801,
       0xfcbaed98765432107001,
       0x11afedcb98765432108141,
       0x11afedcb98675432108181,
       0x11afedcb89765432108241,
       0x11afedcb89675432108281,
       0x13bfedca98765432108421,
       0x17bfedca98765432108441,
       0x17bfedca98675432108481,
       0x17bfedca76985432108501,
       0x17bfedca67985432108601,
       0x13bfedac98765432108821,
       0x17bfedac98765432108841,
       0x17bfedac98675432108881,
       0x17bfedac76985432108901,
       0x17bfedac67985432108a01,
       0xcfedba98765432108c01,
       0x13bfeadc98765432109021,
       0x17bfeadc98765432109041,
       0x17bfeadc98675432109081,
       0x17bfeadc76985432109101,
       0x17bfeadc67985432109201,
       0xcfebda98765432109401,
       0xcfebad98765432109801,
       0x13bfaedc9876543210a021,
       0x17bfaedc9876543210a041,
       0x17bfaedc9867543210a081,
       0x17bfaedc7698543210a101,
       0x17bfaedc6798543210a201,
       0xcfbeda9876543210a401,
       0xcfbead9876543210a801,
       0xcfbaed9876543210b001,
       0x13bafedc9876543210c021,
       0x17bafedc9876543210c041,
       0x17bafedc9867543210c081,
       0x17bafedc7698543210c101,
       0x17bafedc6798543210c201,
       0xcbfeda9876543210c401,
       0xcbfead9876543210c801,
       0xcbfaed9876543210d001,
       0xcbafed9876543210e001] (by decide +kernel)
  · exact via ⟨0,4,[2,2,2,2,2,2,0,0,2,0,0,0,0,0,0,0]⟩
      [] (by decide +kernel)
  · exact via ⟨0,6,[4,2,2,1,1,2,2,2,2,2,2,0,0,0,0,0]⟩
      [] (by decide +kernel)
  · exact via ⟨0,6,[4,4,4,2,2,2,0,0,2,0,0,2,0,0,0,0]⟩
      [] (by decide +kernel)
  · exact via ⟨0,4,[2,2,2,2,2,0,2,0,2,0,0,0,0,0,0,0]⟩
      [] (by decide +kernel)
  · exact via ⟨0,6,[4,2,2,1,1,2,2,2,2,2,2,0,0,0,0,0]⟩
      [] (by decide +kernel)
  · exact via ⟨0,6,[4,2,2,1,1,2,2,2,2,2,2,0,0,0,0,0]⟩
      [] (by decide +kernel)
  · exact via ⟨0,6,[4,2,2,1,1,2,2,2,2,2,2,0,0,0,0,0]⟩
      [] (by decide +kernel)
  · exact via ⟨0,6,[4,2,2,1,1,2,2,2,2,2,2,0,0,0,0,0]⟩
      [] (by decide +kernel)
  · exact via ⟨0,4,[2,2,2,1,1,2,0,0,2,0,0,2,0,0,0,0]⟩
      [] (by decide +kernel)
  · exact via ⟨0,6,[4,4,4,2,2,2,0,0,2,0,0,2,0,0,0,0]⟩
      [] (by decide +kernel)
  · exact via ⟨0,4,[2,2,2,2,2,0,0,2,2,0,0,0,0,0,0,0]⟩
      [] (by decide +kernel)
  · exact via ⟨0,6,[4,2,2,1,1,2,2,2,2,2,2,0,0,0,0,0]⟩
      [] (by decide +kernel)
  · exact via ⟨0,6,[4,2,2,1,1,2,2,2,2,2,2,0,0,0,0,0]⟩
      [] (by decide +kernel)
  · exact via ⟨0,6,[4,2,2,1,1,2,2,2,2,2,2,0,0,0,0,0]⟩
      [] (by decide +kernel)
  · exact via ⟨0,6,[2,2,4,1,1,2,2,0,2,2,0,2,2,0,0,0]⟩
      [] (by decide +kernel)
  · exact via ⟨0,5,[1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]⟩
      [0x5fedcba98765432100138,
       0x5fedcba98756431200158,
       0x4fedcba98765432100198,
       0x3fedcba98765432100262,
       0x3fedcba98756431200264,
       0x2fedcba987654321002a4,
       0x2fedcba987564312002c2,
       0x19fedc6b958a7431020382,
       0x19fedc6b9587a430120384,
       0x3fedcb9a8765432100462,
       0x3fedcb9a8756431200464,
       0x2fedcb9a87654321004a4,
       0x2fedcb9a87564312004c2,
       0x19fedc69b58a7431020582,
       0x19fedc69b587a430120584,
       0x1fedcba98765432100624,
       0x1fedcba98756431200642,
       0x1cfedc5b97a68430210a24,
       0x1cfedc5b97a86432010a42,
       0x1a43210ba9dec6587f0a82,
       0x1a43210ba9dce6578f0a84,
       0x1cfedc59b7a68430210c24,
       0x1cfedc59b7a86432010c42,
       0x1a43210ab9dec6587f0c82,
       0x1a43210ab9dce6578f0c84,
       0x1dfed97cb5a68430211124,
       0x1dfed97cb5a86432011142,
       0x1b43210ba9dec6587f1182,
       0x1b43210ba9dce6578f1184,
       0xfedcba98765432101224,
       0xfedcba98756431201242,
       0xfedcb9a8765432101424,
       0xfedcb9a8756431201442,
       0x1dfe9d7cb5a68430212124,
       0x1dfe9d7cb5a86432012142,
       0x1b43120ba9dec6587f2182,
       0x1b43120ba9dce6578f2184,
       0xfecdba98765432102224,
       0xfecdba98756431202242,
       0xfecdb9a8765432102424,
       0xfecdb9a8756431202442,
       0x1df9ed7cb5a68430214124,
       0x1df9ed7cb5a86432014142,
       0x1b41320ba9dec6587f4182,
       0x1b41320ba9dce6578f4184,
       0xfcedba98765432104224,
       0xfcedba98756431204242,
       0xfcedb9a8765432104424,
       0xfcedb9a8756431204442,
       0x1d9fed7cb5a68430218124,
       0x1d9fed7cb5a86432018142,
       0x1b14320ba9dec6587f8182,
       0x1b14320ba9dce6578f8184,
       0xcfedba98765432108224,
       0xcfedba98756431208242,
       0xcfedb9a8765432108424,
       0xcfedb9a8756431208442] (by decide +kernel)
  · exact via ⟨0,4,[2,2,2,2,2,0,2,0,2,0,0,0,0,0,0,0]⟩
      [] (by decide +kernel)
  · exact via ⟨0,6,[4,2,2,1,1,2,2,2,2,2,2,0,0,0,0,0]⟩
      [] (by decide +kernel)
  · exact via ⟨0,6,[4,2,2,1,1,2,2,2,2,2,2,0,0,0,0,0]⟩
      [] (by decide +kernel)
  · exact via ⟨0,6,[2,2,4,1,1,2,2,0,2,2,0,2,2,0,0,0]⟩
      [] (by decide +kernel)
  · exact via ⟨0,6,[2,2,0,0,0,1,1,4,2,2,2,0,2,2,0,2]⟩
      [] (by decide +kernel)
  · exact via ⟨2,2,[3,3,3,3,3,0,2,0,0,4,3,3,3,3,3,0]⟩
      [] (by decide +kernel)
  · exact via ⟨4,4,[6,7,6,4,4,0,4,1,0,7,8,7,6,7,6,1]⟩
      [0xfcdeb9a7865431201518] (by decide +kernel)

theorem merge0704
    (h0224 : Frontier rows0224)
    (h0256 : Frontier rows0256)
    (h0288 : Frontier rows0288)
    (h0416 : Frontier rows0416)
    (h0448 : Frontier rows0448)
    (h0544 : Frontier rows0544)
    (h0608 : Frontier rows0608)
    (h0640 : Frontier rows0640)
    (h0672 : Frontier rows0672) : Frontier rows0704 := by
  refine extend ?_ links0704
  unfold ext0704
  refine put (fetch h0224 13 rfl) ?_
  refine put (fetch h0256 30 rfl) ?_
  refine put (fetch h0288 8 rfl) ?_
  refine put (fetch h0288 13 rfl) ?_
  refine put (fetch h0416 0 rfl) ?_
  refine put (fetch h0416 17 rfl) ?_
  refine put (fetch h0416 31 rfl) ?_
  refine put (fetch h0448 6 rfl) ?_
  refine put (fetch h0448 7 rfl) ?_
  refine put (fetch h0448 8 rfl) ?_
  refine put (fetch h0448 22 rfl) ?_
  refine put (fetch h0448 23 rfl) ?_
  refine put (fetch h0544 5 rfl) ?_
  refine put (fetch h0544 6 rfl) ?_
  refine put (fetch h0544 8 rfl) ?_
  refine put (fetch h0544 9 rfl) ?_
  refine put (fetch h0544 10 rfl) ?_
  refine put (fetch h0544 11 rfl) ?_
  refine put (fetch h0608 14 rfl) ?_
  refine put (fetch h0640 1 rfl) ?_
  refine put (fetch h0640 6 rfl) ?_
  refine put (fetch h0640 23 rfl) ?_
  refine put (fetch h0640 24 rfl) ?_
  refine put (fetch h0640 25 rfl) ?_
  refine put (fetch h0640 26 rfl) ?_
  refine put (fetch h0640 27 rfl) ?_
  refine put (fetch h0640 28 rfl) ?_
  refine put (fetch h0640 29 rfl) ?_
  refine put (fetch h0640 30 rfl) ?_
  refine put (fetch h0640 31 rfl) ?_
  refine put (fetch h0672 0 rfl) ?_
  refine put (fetch h0672 1 rfl) ?_
  refine put (fetch h0672 2 rfl) ?_
  refine put (fetch h0672 3 rfl) ?_
  refine put (fetch h0672 7 rfl) ?_
  refine put (fetch h0672 9 rfl) ?_
  refine put (fetch h0672 10 rfl) ?_
  refine put (fetch h0672 11 rfl) ?_
  refine put (fetch h0672 13 rfl) ?_
  refine put (fetch h0672 16 rfl) ?_
  refine put (fetch h0672 20 rfl) ?_
  refine put (fetch h0672 25 rfl) ?_
  refine put (fetch h0672 28 rfl) ?_
  refine put (fetch h0672 29 rfl) ?_
  refine put (fetch h0672 30 rfl) ?_
  refine put (fetch h0672 31 rfl) ?_
  exact noItems

end Eight.Table
