module

public import Lemma040.EightTable

@[expose] public section

namespace Eight.Table
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 12000000

def ext0384 : List Pos := [⟨14,[15,23,225,353,1570,2596,5188]⟩,
  ⟨14,[33184,33216,36352,61440,4737,4738,8964,5380]⟩,
  ⟨14,[15,23,225,801,1122,1348,2434]⟩,
  ⟨14,[15,23,225,801,1122,1412,2370]⟩,
  ⟨14,[15,23,225,801,1122,1412,2434]⟩,
  ⟨14,[33184,33216,36352,61440,4737,9345,17153,5378]⟩,
  ⟨14,[33184,33216,36352,61440,4737,9345,17153,8962]⟩,
  ⟨14,[15,23,225,801,1122,1412,2690]⟩,
  ⟨14,[33184,33216,36352,61440,4737,8834,17153,5378]⟩,
  ⟨14,[15,23,225,801,1122,2340,1410]⟩,
  ⟨4,[33600,33664,52224,61440,17665,5378,5636]⟩,
  ⟨14,[15,23,225,801,1122,2370,4676]⟩,
  ⟨14,[15,23,225,801,1122,2372,1410]⟩,
  ⟨14,[15,23,225,801,1122,2372,4482]⟩,
  ⟨14,[15,23,225,801,1122,2372,6180]⟩,
  ⟨14,[33184,33216,36352,61440,4737,8834,4868,5378]⟩,
  ⟨14,[33184,33216,36352,61440,4737,8834,4868,9473]⟩,
  ⟨14,[15,23,225,801,1346,1666,2436]⟩,
  ⟨14,[33600,33664,52224,61440,16643,5633,10753,6404]⟩,
  ⟨14,[15,23,225,801,1346,1668,2372]⟩,
  ⟨14,[15,23,225,801,1346,1668,2434]⟩,
  ⟨14,[15,23,225,801,1346,2372,120]⟩,
  ⟨14,[15,23,225,801,1346,2372,344]⟩]

theorem links0384 : Linked ext0384 rows0384 := by
  unfold rows0384
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, True.intro⟩
  · exact via ⟨0,8,[6,4,4,2,2,4,2,2,2,2,0,0,0,0,0,0]⟩
      [] (by decide +kernel)
  · exact via ⟨0,6,[2,2,4,1,1,0,2,2,4,0,2,2,0,0,0,0]⟩
      [] (by decide +kernel)
  · exact via ⟨0,6,[2,4,2,1,1,2,2,0,2,0,4,2,0,0,0,0]⟩
      [] (by decide +kernel)
  · exact via ⟨0,6,[2,2,4,1,1,2,2,0,2,0,2,2,2,0,0,0]⟩
      [] (by decide +kernel)
  · exact via ⟨0,5,[1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]⟩
      [0x19fedcba98765432100078,
       0x19fedcba76985432100138,
       0x1afedcba98765432100158,
       0x3fedcba98765432100198,
       0x3fedcba76985432100258,
       0xdfedcb97865a4320102c2,
       0xdfedc9b7865a4302102c4,
       0xdfedcb96578a432010382,
       0xdfedc9b6578a430210384,
       0x8fedcba986754312004a4,
       0x2fedcba98765432100584,
       0x8fedcba67985431200624,
       0x2fedcba76985432100644,
       0x17fedcba98765432100684,
       0x8fedcab986754321008a2,
       0x2fedcab98765431200982,
       0x8fedcab67985432100a22,
       0x2fedcab76985431200a42,
       0x17fedcab98765431200a82,
       0x1fedcba98765432100c22,
       0x1fedcab98765431200c24,
       0xe543021dcbae7698f1062,
       0xe543012dcbae7689f1064,
       0xe543021badce7698f1122,
       0xe543012badce7689f1124,
       0x12fed9a7c586b431021182,
       0x12fed97ac586b430121184,
       0x12fed9a786c5b431021242,
       0x12fed97a86c5b430121244,
       0xfedcba98765432101424,
       0xfedcab98765431201822,
       0xe540321dcbae7698f2062,
       0xe540312dcbae7689f2064,
       0xe540321badce7698f2122,
       0xe540312badce7689f2124,
       0x12fe9da7c586b431022182,
       0x12fe9d7ac586b430122184,
       0x12fe9da786c5b431022242,
       0x12fe9d7a86c5b430122244,
       0xfecdba98765432102424,
       0xfecdab98765431202822,
       0xe504321dcbae7698f4062,
       0xe504312dcbae7689f4064,
       0xe504321badce7698f4122,
       0xe504312badce7689f4124,
       0x12f9eda7c586b431024182,
       0x12f9ed7ac586b430124184,
       0x12f9eda786c5b431024242,
       0x12f9ed7a86c5b430124244,
       0xfcedba98765432104424,
       0xfcedab98765431204822,
       0xe054321dcbae7698f8062,
       0xe054312dcbae7689f8064,
       0xe054321badce7698f8122,
       0xe054312badce7689f8124,
       0x129feda7c586b431028182,
       0x129fed7ac586b430128184,
       0x129feda786c5b431028242,
       0x129fed7a86c5b430128244,
       0xcfedba98765432108424,
       0xcfedab98765431208822] (by decide +kernel)
  · exact via ⟨0,6,[2,4,0,0,0,2,2,2,4,2,2,2,0,0,0,0]⟩
      [] (by decide +kernel)
  · exact via ⟨0,7,[5,4,4,2,2,3,1,1,2,2,0,0,0,0,0,0]⟩
      [] (by decide +kernel)
  · exact via ⟨0,8,[6,4,4,2,2,4,2,2,2,2,0,0,0,0,0,0]⟩
      [] (by decide +kernel)
  · exact via ⟨0,6,[4,2,2,1,1,4,2,2,2,2,0,0,0,0,0,0]⟩
      [] (by decide +kernel)
  · exact via ⟨0,6,[2,2,4,1,1,0,2,2,2,2,2,2,0,0,0,0]⟩
      [] (by decide +kernel)
  · exact via ⟨0,6,[4,0,0,0,0,1,1,4,2,2,2,0,2,2,0,2]⟩
      [] (by decide +kernel)
  · exact via ⟨0,4,[1,1,0,0,0,0,0,1,1,2,2,2,1,1,0,2]⟩
      [] (by decide +kernel)
  · exact via ⟨2,2,[4,3,3,2,2,0,1,0,0,4,4,3,4,4,3,0]⟩
      [] (by decide +kernel)
  · exact via ⟨0,6,[0,2,0,0,0,1,1,2,4,2,2,2,2,2,0,2]⟩
      [] (by decide +kernel)
  · exact via ⟨0,4,[0,0,0,0,0,2,2,2,2,2,0,0,0,2,0,2]⟩
      [] (by decide +kernel)
  · exact via ⟨0,4,[1,2,0,0,0,0,0,1,2,2,1,1,1,2,0,1]⟩
      [] (by decide +kernel)
  · exact via ⟨1,1,[2,2,1,1,1,0,0,0,1,2,2,2,2,2,1,0]⟩
      [] (by decide +kernel)
  · exact via ⟨5,5,[12,12,0,0,0,0,0,12,12,12,12,0,6,18,6,6]⟩
      [] (by decide +kernel)
  · exact via ⟨1,1,[2,2,0,0,0,0,0,2,2,3,2,1,2,3,1,1]⟩
      [0x7fedcba98765432101501,
       0x6fedcba98765432101502,
       0x5fedcba98765432101504,
       0x5fedcba98765423101508,
       0x5fedcba98765243101510,
       0x17fba9edc8765432101901,
       0x4fedcba98765432101d00,
       0x3fedcba98765432102260,
       0x13fecdba97865431022304,
       0x13fecdba97865413022308,
       0x13fecdba97865143022310,
       0x18fb9aecd8765432102901,
       0x2fedcba98765432103900,
       0x18fedcba98765432104301,
       0x17fecdb9a8765432104501,
       0x2fb9aecd8765432104700,
       0x18bd0a1cf765432e94901,
       0x4fb9aecd8765432105500,
       0xfedcba9876543210800f,
       0xfedcba98765342108017,
       0xfedcba9876532410801b] (by decide +kernel)
  · exact via ⟨0,4,[0,0,0,0,0,2,2,2,2,2,0,0,2,0,0,2]⟩
      [] (by decide +kernel)
  · exact via ⟨0,4,[0,2,0,0,0,0,0,0,2,2,2,2,2,0,0,2]⟩
      [] (by decide +kernel)
  · exact via ⟨0,6,[2,2,0,0,0,1,1,4,2,4,0,0,2,2,0,2]⟩
      [] (by decide +kernel)
  · exact via ⟨0,5,[0,1,0,0,0,1,1,2,3,2,1,2,1,2,0,2]⟩
      [] (by decide +kernel)
  · exact via ⟨0,5,[2,1,0,0,0,0,0,2,2,2,1,1,3,2,1,1]⟩
      [] (by decide +kernel)
  · exact via ⟨0,5,[2,1,1,0,0,0,0,3,1,3,1,1,2,1,1,1]⟩
      [] (by decide +kernel)
  · exact via ⟨0,5,[2,1,0,0,0,0,0,3,1,3,2,1,2,1,1,1]⟩
      [] (by decide +kernel)
  · exact via ⟨0,6,[0,2,0,0,0,1,1,2,4,2,2,2,2,0,2,2]⟩
      [] (by decide +kernel)
  · exact via ⟨0,5,[0,1,0,0,0,1,1,2,3,2,1,0,1,2,2,2]⟩
      [] (by decide +kernel)
  · exact via ⟨1,1,[0,0,0,0,0,0,0,6,6,6,0,0,0,0,0,6]⟩
      [] (by decide +kernel)
  · exact via ⟨1,1,[2,2,0,0,0,0,0,4,0,4,2,2,2,2,0,2]⟩
      [0x9fedcba98765432101260,
       0x2cfedcba98765432101304,
       0x2cfedcba98765423101308,
       0x2cfedcba98765243101310,
       0x8fedcba98765432101902,
       0x7fedcba98765432102301,
       0x2dfecdba98765432012304,
       0x2dfecdba98765423012308,
       0x2dfecdba98765243012310,
       0x2f82cb10e9f76543da2501,
       0xcfedcba98765432102901,
       0x6fedcba98765432102b00,
       0x5fedcba98765432103900,
       0x25fedcba98765432104301,
       0x23fcedba97865432014302,
       0x4fedcba98765432104304,
       0x4fedcba98765423104308,
       0x4fedcba98765243104310,
       0x3fedcba98765432104700,
       0x2fedcba98765432104b00,
       0x1fedcba98765432106300,
       0xfedcba9876534210430c,
       0xfedcba98765432104314,
       0xfedcba98765423104318] (by decide +kernel)
  · exact via ⟨0,5,[1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]⟩
      [0x17fedcba98765432100138,
       0x16fedcba98765432100158,
       0x16fedcab98675431200198,
       0x15fedcba98765432100264,
       0x15fedcab986754312002a2,
       0x2afedcb97865a4320102c2,
       0x2afedc9b7856a4302102c4,
       0x20fedcba98765431200464,
       0x2afedcba986754321004a2,
       0x21fedcba986754312004a4,
       0x25fedcba67985431200624,
       0x14fedcba98765432100644,
       0x2ffedcba98765432100682,
       0x32fedcba67895431200684,
       0x21fedcab98765432100862,
       0x2afedcab98765431200864,
       0x20fedcab986754321008a2,
       0x25fedcab67895432100a22,
       0x32fedcab67985432100a42,
       0x2ffedcab98675431200a44,
       0x14fedcab98675431200a82,
       0x32fedc95b7a68432010c22,
       0x32fedc59b76a8430210c24,
       0x2bfedacb98765431201064,
       0x2bfedabc986754321010a2,
       0x29fedacb76985432101122,
       0x29fedabc76895431201124,
       0x1efed4c3b2a19876051142,
       0x2cfed79ac586b430121144,
       0x2cfed7a9c568b431021182,
       0x1efed43cb21a9870651184,
       0xb432be1adc9065f871244,
       0xb432b1ead9c0658f71282,
       0x432bea0cd1965f871424,
       0x432bae0c1d9658f71822,
       0x2bfeadcb98765431202064,
       0x2bfeadbc986754321020a2,
       0x29feadcb76985432102122,
       0x29feadbc76895431202124,
       0x1efe4dc3b2a19876052142,
       0x2cfe7d9ac586b430122144,
       0x2cfe7da9c568b431022182,
       0x1efe4d3cb21a9870652184,
       0xb43b2e1adc9065f872244,
       0xb43b21ead9c0658f72282,
       0x43b2ea0cd1965f872424,
       0x43b2ae0c1d9658f72822,
       0x2bfaedcb98765431204064,
       0x2bfaedbc986754321040a2,
       0x29faedcb76985432104122,
       0x29faedbc76895431204124,
       0x1ef4edc3b2a19876054142,
       0x2cf7ed9ac586b430124144,
       0x2cf7eda9c568b431024182,
       0x1ef4ed3cb21a9870654184,
       0xb4b32e1adc9065f874244,
       0xb4b321ead9c0658f74282,
       0x4b32ea0cd1965f874424,
       0x4b32ae0c1d9658f74822,
       0x2bafedcb98765431208064,
       0x2bafedbc986754321080a2,
       0x29afedcb76985432108122,
       0x29afedbc76895431208124,
       0x1e4fedc3b2a19876058142,
       0x2c7fed9ac586b430128144,
       0x2c7feda9c568b431028182,
       0x1e4fed3cb21a9870658184,
       0xbb432e1adc9065f878244,
       0xbb4321ead9c0658f78282,
       0xb432ea0cd1965f878424,
       0xb432ae0c1d9658f78822] (by decide +kernel)
  · exact via ⟨0,8,[6,4,4,2,2,4,2,2,2,2,0,0,0,0,0,0]⟩
      [] (by decide +kernel)

theorem merge0384
    (h0032 : Frontier rows0032)
    (h0064 : Frontier rows0064)
    (h0256 : Frontier rows0256)
    (h0288 : Frontier rows0288)
    (h0320 : Frontier rows0320)
    (h0352 : Frontier rows0352) : Frontier rows0384 := by
  refine extend ?_ links0384
  unfold ext0384
  refine put (fetch h0032 26 rfl) ?_
  refine put (fetch h0064 0 rfl) ?_
  refine put (fetch h0256 9 rfl) ?_
  refine put (fetch h0256 27 rfl) ?_
  refine put (fetch h0256 29 rfl) ?_
  refine put (fetch h0256 31 rfl) ?_
  refine put (fetch h0288 2 rfl) ?_
  refine put (fetch h0288 9 rfl) ?_
  refine put (fetch h0288 10 rfl) ?_
  refine put (fetch h0288 21 rfl) ?_
  refine put (fetch h0288 28 rfl) ?_
  refine put (fetch h0320 1 rfl) ?_
  refine put (fetch h0320 7 rfl) ?_
  refine put (fetch h0320 12 rfl) ?_
  refine put (fetch h0320 18 rfl) ?_
  refine put (fetch h0320 19 rfl) ?_
  refine put (fetch h0320 20 rfl) ?_
  refine put (fetch h0352 16 rfl) ?_
  refine put (fetch h0352 18 rfl) ?_
  refine put (fetch h0352 26 rfl) ?_
  refine put (fetch h0352 27 rfl) ?_
  refine put (fetch h0352 30 rfl) ?_
  refine put (fetch h0352 31 rfl) ?_
  exact noItems

end Eight.Table
