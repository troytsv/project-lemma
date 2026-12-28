module

public import Lemma040.EightTable

@[expose] public section

namespace Eight.Table
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 12000000

def ext1184 : List Pos := [⟨14,[15,23,225,801,1122,312]⟩,
  ⟨14,[15,23,225,801,1122,1080]⟩,
  ⟨14,[15,23,225,801,1122,2340,344]⟩,
  ⟨14,[15,23,225,801,1122,2340,4482]⟩,
  ⟨4,[15,23,225,801,1122,2340]⟩,
  ⟨14,[15,23,225,801,1122,2372,312]⟩,
  ⟨14,[15,23,225,801,1122,2372,5156]⟩,
  ⟨4,[33600,33664,52224,61440,17665,16646,5634]⟩,
  ⟨4,[15,23,225,801,1122,3108]⟩,
  ⟨4,[15,23,225,801,1122,6178]⟩,
  ⟨14,[15,51,197,785,1108,1176]⟩,
  ⟨14,[15,51,197,785,1108,1316]⟩,
  ⟨14,[15,51,197,785,1108,1346]⟩,
  ⟨14,[15,51,197,785,1108,1410,2200]⟩,
  ⟨14,[15,51,197,785,1108,1410,2340]⟩,
  ⟨4,[15,51,197,785,1108,1410]⟩,
  ⟨14,[15,51,197,785,1108,2136]⟩,
  ⟨14,[15,51,197,785,1108,2200]⟩,
  ⟨14,[15,51,197,785,1108,2340]⟩,
  ⟨14,[15,51,197,785,1108,2370,1316]⟩,
  ⟨14,[15,51,197,785,1108,2370,4184]⟩,
  ⟨14,[15,51,197,785,1108,2370,4388]⟩,
  ⟨14,[15,51,197,785,1108,2370,6164]⟩,
  ⟨4,[15,51,197,785,1108,2370]⟩,
  ⟨4,[15,51,197,785,1108,6164]⟩,
  ⟨14,[15,51,197,785,1112,356]⟩,
  ⟨14,[15,51,197,785,1112,360]⟩,
  ⟨14,[15,51,197,785,1112,404]⟩,
  ⟨14,[15,51,197,785,1112,424]⟩,
  ⟨14,[15,51,197,785,1112,450]⟩,
  ⟨14,[15,51,197,785,1112,834]⟩,
  ⟨4,[35136,49536,36352,61440,4865,16962,6274]⟩,
  ⟨14,[15,51,197,785,1112,1316,6164]⟩,
  ⟨4,[15,51,197,785,1112,1316]⟩,
  ⟨14,[15,51,197,785,1112,1346]⟩,
  ⟨14,[15,51,197,785,1112,1410,2200]⟩,
  ⟨14,[15,51,197,785,1112,1410,2370]⟩,
  ⟨14,[15,51,197,785,1112,1410,2626]⟩,
  ⟨14,[15,51,197,785,1112,1410,3092]⟩,
  ⟨4,[15,51,197,785,1112,1410]⟩,
  ⟨14,[15,51,197,785,1112,2200]⟩,
  ⟨14,[15,51,197,785,1112,2370,356]⟩,
  ⟨14,[15,51,197,785,1112,2370,360]⟩,
  ⟨14,[15,51,197,785,1112,2370,404]⟩,
  ⟨14,[15,51,197,785,1112,2370,424]⟩,
  ⟨14,[15,51,197,785,1112,2370,612]⟩,
  ⟨14,[15,51,197,785,1112,2370,616]⟩,
  ⟨14,[15,51,197,785,1112,2370,706]⟩,
  ⟨14,[15,51,197,785,1112,2370,1602]⟩,
  ⟨14,[15,51,197,785,1112,2370,2324]⟩,
  ⟨14,[15,51,197,785,1112,2370,2626]⟩,
  ⟨14,[15,51,197,785,1112,2370,3092]⟩]

theorem links1184 : Linked ext1184 rows1184 := by
  unfold rows1184
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, True.intro⟩
  · exact via ⟨0,7,[3,5,1,1,2,2,4,0,2,2,0,2,2,0,0,0]⟩
      [] (by decide +kernel)
  · exact via ⟨0,5,[3,2,1,1,3,2,1,0,1,1,1,1,1,0,0,0]⟩
      [] (by decide +kernel)
  · exact via ⟨0,5,[1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]⟩
      [0x2bfedcba98765432100164,
       0x2cfedcba98765432100168,
       0x2dfedcba98765432100194,
       0x15fedcb93158704a620198,
       0x2efedcba987654321001a8,
       0x2ffedcba98765432100264,
       0x30fedcba98765432100268,
       0x31fedcba987654321002c2,
       0x15fedcba76983254100514,
       0x21543201dca97e6b8f0524,
       0x26fedcba98765432100582,
       0x32fedcba98765432100642,
       0x27fedcba89765432100682,
       0xffedcab98675432100894,
       0x25fedcab98675432100898,
       0x33fedcba98765432100914,
       0x10fedcab67983254100a14,
       0x34fedcba98765432100a42,
       0x35fedcba98765432100c14,
       0x16fedabc98765432101054,
       0x8fed4b398c2701a651058,
       0x17fedabc76983254101114,
       0x5fed43cb2a19876051142,
       0x1fedcba98765432101242,
       0xfedcba98765432101814,
       0x16feadbc98765432102054,
       0x8fe4db398c2701a652058,
       0x17feadbc76983254102114,
       0x5fe4d3cb2a19876052142,
       0x1fecdba98765432102242,
       0xfecdba98765432102814,
       0x16faedbc98765432104054,
       0x8f4edb398c2701a654058,
       0x17faedbc76983254104114,
       0x5f4ed3cb2a19876054142,
       0x1fcedba98765432104242,
       0xfcedba98765432104814,
       0x16afedbc98765432108054,
       0x84fedb398c2701a658058,
       0x17afedbc76983254108114,
       0x54fed3cb2a19876058142,
       0x1cfedba98765432108242,
       0xcfedba98765432108814] (by decide +kernel)
  · exact via ⟨0,6,[4,2,4,2,2,0,2,2,0,0,2,2,0,0,0,0]⟩
      [] (by decide +kernel)
  · exact via ⟨0,7,[5,3,3,1,4,2,2,2,2,2,0,0,0,0,0,0]⟩
      [] (by decide +kernel)
  · exact via ⟨0,5,[1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]⟩
      [0xfedcba98765432100164,
       0xfedcba89765432100264,
       0x25fedcba98765432100524,
       0x25fedcba89765432100624,
       0x3fedcba98765432100942,
       0x3fedcba89765432100a42,
       0x3fedbca98765432101142,
       0x3fedbca89765432101242] (by decide +kernel)
  · exact via ⟨0,5,[1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]⟩
      [0x1ffedcba98765432100164,
       0x20fedcba98765432100168,
       0x21fedcba98765432100194,
       0x11fedcb93158704a620198,
       0x22fedcba987654321001a8,
       0x23fedcba987654321001c2,
       0x1ffedcba89765432100264,
       0x20fedcba89765432100268,
       0x21fedcba89765432100294,
       0x11fedcb91358704a620298,
       0x22fedcba897654321002a8,
       0x23fedcba897654321002c2,
       0x24fedcba98765432100342,
       0x10fedcba98675432100494,
       0x7fedcb29843701a650498,
       0x11fedcba76983254100514,
       0x27fedcba98765432100524,
       0x28fedcba98765432100542,
       0x2dfedcba98765432100582,
       0x11fedcba67983254100614,
       0x27fedcba89765432100624,
       0x28fedcba89765432100642,
       0x2dfedcba89765432100682,
       0x16fedcab98765432100854,
       0xefedc4398b2701a650858,
       0x17fedcab98675432100894,
       0x2efedcba98765432100898,
       0x18fedcab76983254100914,
       0x3fedcba98765432100942,
       0x18fedcab67983254100a14,
       0x3fedcba89765432100a42,
       0x2fedcba98765432100c14,
       0x16fedacb98765432101054,
       0xefed4c398b2701a651058,
       0x17fedacb98675432101094,
       0x2efedbca98765432101098,
       0x18fedacb76983254101114,
       0x3fedbca98765432101142,
       0x18fedacb67983254101214,
       0x3fedbca89765432101242,
       0x2fedbca98765432101414,
       0xfedcba98765432101814,
       0x16feadcb98765432102054,
       0xefe4dc398b2701a652058,
       0x17feadcb98675432102094,
       0x2efebdca98765432102098,
       0x18feadcb76983254102114,
       0x3febdca98765432102142,
       0x18feadcb67983254102214,
       0x3febdca89765432102242,
       0x2febdca98765432102414,
       0xfecdba98765432102814,
       0xfecbda98765432103014,
       0x16faedcb98765432104054,
       0xef4edc398b2701a654058,
       0x17faedcb98675432104094,
       0x2efbedca98765432104098,
       0x18faedcb76983254104114,
       0x3fbedca98765432104142,
       0x18faedcb67983254104214,
       0x3fbedca89765432104242,
       0x2fbedca98765432104414,
       0xfcedba98765432104814,
       0xfcebda98765432105014,
       0xfcbeda98765432106014,
       0x16afedcb98765432108054,
       0xe4fedc398b2701a658058,
       0x17afedcb98675432108094,
       0x2ebfedca98765432108098,
       0x18afedcb76983254108114,
       0x3bfedca98765432108142,
       0x18afedcb67983254108214,
       0x3bfedca89765432108242,
       0x2bfedca98765432108414,
       0xcfedba98765432108814,
       0xcfebda98765432109014,
       0xcfbeda9876543210a014,
       0xcbfeda9876543210c014] (by decide +kernel)
  · exact via ⟨0,6,[4,3,4,2,2,1,2,2,1,1,0,0,0,0,0,0]⟩
      [] (by decide +kernel)
  · exact via ⟨0,7,[5,3,4,2,3,1,2,2,2,2,0,0,0,0,0,0]⟩
      [] (by decide +kernel)
  · exact via ⟨0,8,[6,4,4,2,4,2,2,2,2,2,0,0,0,0,0,0]⟩
      [] (by decide +kernel)
  · exact via ⟨0,6,[4,2,3,1,3,1,2,2,2,2,0,0,0,0,0,0]⟩
      [] (by decide +kernel)
  · exact via ⟨0,7,[5,3,4,2,3,1,2,2,2,2,0,0,0,0,0,0]⟩
      [] (by decide +kernel)
  · exact via ⟨0,7,[5,3,3,1,4,2,2,2,2,2,0,0,0,0,0,0]⟩
      [] (by decide +kernel)
  · exact via ⟨0,8,[6,4,4,2,4,2,2,2,2,2,0,0,0,0,0,0]⟩
      [] (by decide +kernel)
  · exact via ⟨0,6,[4,2,3,1,3,1,2,2,2,2,0,0,0,0,0,0]⟩
      [] (by decide +kernel)
  · exact via ⟨0,4,[2,2,1,1,1,1,1,1,1,1,2,0,0,0,0,0]⟩
      [] (by decide +kernel)
  · exact via ⟨0,7,[3,5,2,2,1,1,2,2,4,0,2,2,0,0,0,0]⟩
      [] (by decide +kernel)
  · exact via ⟨0,4,[2,2,1,1,1,1,1,1,1,1,1,1,0,0,0,0]⟩
      [] (by decide +kernel)
  · exact via ⟨0,6,[4,3,4,2,2,1,2,2,1,1,0,0,0,0,0,0]⟩
      [] (by decide +kernel)
  · exact via ⟨0,7,[5,3,4,2,3,1,2,2,2,2,0,0,0,0,0,0]⟩
      [] (by decide +kernel)
  · exact via ⟨0,7,[5,3,4,2,3,1,2,2,2,2,0,0,0,0,0,0]⟩
      [] (by decide +kernel)
  · exact via ⟨0,7,[5,3,3,1,4,2,2,2,2,2,0,0,0,0,0,0]⟩
      [] (by decide +kernel)
  · exact via ⟨0,6,[4,4,2,2,2,2,2,0,2,0,2,0,0,0,0,0]⟩
      [] (by decide +kernel)
  · exact via ⟨0,4,[2,2,1,1,1,1,1,1,1,1,2,0,0,0,0,0]⟩
      [] (by decide +kernel)
  · exact via ⟨0,5,[3,3,2,2,1,1,1,1,2,0,1,1,0,0,0,0]⟩
      [] (by decide +kernel)
  · exact via ⟨0,4,[2,2,1,1,1,1,1,1,1,1,1,1,0,0,0,0]⟩
      [] (by decide +kernel)
  · exact via ⟨0,5,[1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]⟩
      [0x7fedcba987654321000d8,
       0x6fedcba98765432100158,
       0x6fedcba76983254100164,
       0x5fedcba98765432100198,
       0x4fedcba987654321001a4,
       0x4fedcba76983254100258,
       0x5fedcba76983254100264,
       0x7fedcba76983254100324,
       0x3fedcba98765432100458,
       0x40fedcba98675432100498,
       0x3fedcba76983254100524,
       0x1ffedcb2a1437698050582,
       0x40fedcba67983254100624,
       0x1ffedcb243a19876050642,
       0x2fedcba98765432100682,
       0x4dfedcab98765432100858,
       0x4dfedcab76983254100924,
       0x1cfedc43b2a19876050942,
       0x1fedcba98765432100982,
       0x1fedcba76983254100a42,
       0xfedcba98765432100a82,
       0x30fedacb98765432101054,
       0x18fedacb98765432101058,
       0x30fedacb76983254101114,
       0x18fedacb76983254101124,
       0x2154376921dc08bfae1414,
       0x30feadcb98765432102054,
       0x18feadcb98765432102058,
       0x30feadcb76983254102114,
       0x18feadcb76983254102124,
       0x2154736921dc08bfae2414,
       0x30faedcb98765432104054,
       0x18faedcb98765432104058,
       0x30faedcb76983254104114,
       0x18faedcb76983254104124,
       0x2157436921dc08bfae4414,
       0x30afedcb98765432108054,
       0x18afedcb98765432108058,
       0x30afedcb76983254108114,
       0x18afedcb76983254108124,
       0x2175436921dc08bfae8414] (by decide +kernel)
  · exact via ⟨0,5,[1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]⟩
      [0x13fedcba987654321000d8,
       0x12fedcba98765432100158,
       0x12fedcba76983254100164,
       0x11fedcba98765432100168,
       0x10fedcba98765432100194,
       0xffedcba98765432100198,
       0xefedcba987654321001a4,
       0xdfedcba987654321001a8,
       0x10fedcba76983254100254,
       0xefedcba76983254100258,
       0xffedcba76983254100264,
       0xdfedcba76983254100268,
       0xcfedcba987654321002c2,
       0x13fedcba76983254100324,
       0xcfedcba76983254100382,
       0x27fedcba98765432100454,
       0x3dfedcba98765432100458,
       0x2afedcba98675432100494,
       0x42fedcba98675432100498,
       0x27fedcba76983254100514,
       0x3dfedcba76983254100524,
       0x1bfedcb2a1437698050582,
       0x2afedcba67983254100614,
       0x42fedcba67983254100624,
       0x1bfedcb243a19876050642,
       0xbfedcba98765432100682,
       0x32fedcab98765432100854,
       0x18fedcab98765432100858,
       0x32fedcab76983254100914,
       0x18fedcab76983254100924,
       0x1ffedc43b2a19876050942,
       0xafedcba98765432100982,
       0xafedcba76983254100a42,
       0x9fedcba98765432100a82,
       0xfedcba98765432100c14,
       0x32fedacb98765432101054,
       0x18fedacb98765432101058,
       0x32fedacb76983254101114,
       0x18fedacb76983254101124,
       0x1ffed4c3b2a19876051142,
       0xafedbca98765432101182,
       0xafedbca76983254101242,
       0x9fedbca98765432101282,
       0xfedbca98765432101414,
       0x32feadcb98765432102054,
       0x18feadcb98765432102058,
       0x32feadcb76983254102114,
       0x18feadcb76983254102124,
       0x1ffe4dc3b2a19876052142,
       0xafebdca98765432102182,
       0xafebdca76983254102242,
       0x9febdca98765432102282,
       0xfebdca98765432102414,
       0x32faedcb98765432104054,
       0x18faedcb98765432104058,
       0x32faedcb76983254104114,
       0x18faedcb76983254104124,
       0x1ff4edc3b2a19876054142,
       0xafbedca98765432104182,
       0xafbedca76983254104242,
       0x9fbedca98765432104282,
       0xfbedca98765432104414,
       0x32afedcb98765432108054,
       0x18afedcb98765432108058,
       0x32afedcb76983254108114,
       0x18afedcb76983254108124,
       0x1f4fedc3b2a19876058142,
       0xabfedca98765432108182,
       0xabfedca76983254108242,
       0x9bfedca98765432108282,
       0xbfedca98765432108414] (by decide +kernel)
  · exact via ⟨0,6,[4,3,4,2,2,1,2,2,1,1,0,0,0,0,0,0]⟩
      [] (by decide +kernel)
  · exact via ⟨0,7,[5,3,4,2,3,1,2,2,2,2,0,0,0,0,0,0]⟩
      [] (by decide +kernel)
  · exact via ⟨0,5,[1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]⟩
      [] (by decide +kernel)
  · exact via ⟨0,5,[1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]⟩
      [0x2fedcba987654321000d8,
       0x1fedcba98765432100158,
       0x1fedcba76983254100164,
       0x1fedcba98675432100198,
       0x1fedcba768932541001a4,
       0x1fedcba89765432100258,
       0x1fedcba67983254100264,
       0x1fedcba89675432100298,
       0x1fedcba678932541002a4,
       0x2fedcba76983254100324,
       0x1bfedcba98765432100458,
       0x1bfedcba98675432100498,
       0x1bfedcba76983254100524,
       0x4fedcba98765432100542,
       0x4fedcba98675432100582,
       0x1bfedcba67983254100624,
       0x4fedcba89765432100642,
       0x4fedcba89675432100682,
       0x1bfedcab98765432100858,
       0x1bfedcab98675432100898,
       0x1bfedcab76983254100924,
       0x4fedcab98765432100942,
       0x4fedcab98675432100982,
       0x1bfedcab67983254100a24,
       0x4fedcab89765432100a42,
       0x4fedcab89675432100a82,
       0x37fedacb98765432101054,
       0x19fedacb98765432101058,
       0x37fedacb98675432101094,
       0x19fedacb98675432101098,
       0x37fedacb76983254101114,
       0x19fedacb76983254101124,
       0x37fedacb67983254101214,
       0x19fedacb67983254101224,
       0x28fed432cb98a170651414,
       0x28fed423cb98a170651814,
       0x37feadcb98765432102054,
       0x19feadcb98765432102058,
       0x37feadcb98675432102094,
       0x19feadcb98675432102098,
       0x37feadcb76983254102114,
       0x19feadcb76983254102124,
       0x37feadcb67983254102214,
       0x19feadcb67983254102224,
       0x28fe4d32cb98a170652414,
       0x28fe4d23cb98a170652814,
       0xfedcba98765432103014,
       0x37faedcb98765432104054,
       0x19faedcb98765432104058,
       0x37faedcb98675432104094,
       0x19faedcb98675432104098,
       0x37faedcb76983254104114,
       0x19faedcb76983254104124,
       0x37faedcb67983254104214,
       0x19faedcb67983254104224,
       0x28f4ed32cb98a170654414,
       0x28f4ed23cb98a170654814,
       0xfdecba98765432105014,
       0xfdceba98765432106014,
       0x37afedcb98765432108054,
       0x19afedcb98765432108058,
       0x37afedcb98675432108094,
       0x19afedcb98675432108098,
       0x37afedcb76983254108114,
       0x19afedcb76983254108124,
       0x37afedcb67983254108214,
       0x19afedcb67983254108224,
       0x284fed32cb98a170658414,
       0x284fed23cb98a170658814,
       0xdfecba98765432109014,
       0xdfceba9876543210a014,
       0xdcfeba9876543210c014] (by decide +kernel)

theorem merge1184
    (h0224 : Frontier rows0224)
    (h0288 : Frontier rows0288)
    (h0320 : Frontier rows0320)
    (h1056 : Frontier rows1056)
    (h1088 : Frontier rows1088)
    (h1120 : Frontier rows1120)
    (h1152 : Frontier rows1152) : Frontier rows1184 := by
  refine extend ?_ links1184
  unfold ext1184
  refine put (fetch h0224 23 rfl) ?_
  refine put (fetch h0224 28 rfl) ?_
  refine put (fetch h0288 20 rfl) ?_
  refine put (fetch h0288 29 rfl) ?_
  refine put (fetch h0288 30 rfl) ?_
  refine put (fetch h0320 3 rfl) ?_
  refine put (fetch h0320 14 rfl) ?_
  refine put (fetch h0320 17 rfl) ?_
  refine put (fetch h0320 28 rfl) ?_
  refine put (fetch h0320 29 rfl) ?_
  refine put (fetch h1056 23 rfl) ?_
  refine put (fetch h1056 24 rfl) ?_
  refine put (fetch h1056 25 rfl) ?_
  refine put (fetch h1088 4 rfl) ?_
  refine put (fetch h1088 6 rfl) ?_
  refine put (fetch h1088 9 rfl) ?_
  refine put (fetch h1088 10 rfl) ?_
  refine put (fetch h1088 11 rfl) ?_
  refine put (fetch h1088 15 rfl) ?_
  refine put (fetch h1088 21 rfl) ?_
  refine put (fetch h1088 27 rfl) ?_
  refine put (fetch h1088 28 rfl) ?_
  refine put (fetch h1088 30 rfl) ?_
  refine put (fetch h1088 31 rfl) ?_
  refine put (fetch h1120 0 rfl) ?_
  refine put (fetch h1120 2 rfl) ?_
  refine put (fetch h1120 3 rfl) ?_
  refine put (fetch h1120 4 rfl) ?_
  refine put (fetch h1120 5 rfl) ?_
  refine put (fetch h1120 6 rfl) ?_
  refine put (fetch h1120 7 rfl) ?_
  refine put (fetch h1152 1 rfl) ?_
  refine put (fetch h1152 3 rfl) ?_
  refine put (fetch h1152 4 rfl) ?_
  refine put (fetch h1152 5 rfl) ?_
  refine put (fetch h1152 15 rfl) ?_
  refine put (fetch h1152 16 rfl) ?_
  refine put (fetch h1152 17 rfl) ?_
  refine put (fetch h1152 18 rfl) ?_
  refine put (fetch h1152 19 rfl) ?_
  refine put (fetch h1152 20 rfl) ?_
  refine put (fetch h1152 21 rfl) ?_
  refine put (fetch h1152 22 rfl) ?_
  refine put (fetch h1152 23 rfl) ?_
  refine put (fetch h1152 24 rfl) ?_
  refine put (fetch h1152 25 rfl) ?_
  refine put (fetch h1152 26 rfl) ?_
  refine put (fetch h1152 27 rfl) ?_
  refine put (fetch h1152 28 rfl) ?_
  refine put (fetch h1152 29 rfl) ?_
  refine put (fetch h1152 30 rfl) ?_
  refine put (fetch h1152 31 rfl) ?_
  exact noItems

end Eight.Table
