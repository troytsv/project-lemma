module

public import Lemma040.EightTable

@[expose] public section

namespace Eight.Table
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 12000000

def ext0288 : List Pos := [⟨14,[15,23,225,353,1570,1604,568]⟩,
  ⟨4,[33600,33664,52224,61440,17665,20738,5636,5640]⟩,
  ⟨4,[33600,33664,52224,61440,17665,5633,10753]⟩,
  ⟨14,[15,23,225,801,1122,1348,2340]⟩,
  ⟨14,[15,23,225,801,1122,1348,2596]⟩,
  ⟨14,[15,23,225,801,1122,1348,2628]⟩,
  ⟨14,[15,23,225,801,1122,1412,312]⟩,
  ⟨14,[15,23,225,801,1122,1412,344]⟩,
  ⟨14,[15,23,225,801,1122,1412,834]⟩,
  ⟨14,[15,23,225,801,1122,1412,836]⟩,
  ⟨14,[15,23,225,801,1122,1412,898]⟩,
  ⟨14,[15,23,225,801,1122,1412,1080]⟩,
  ⟨14,[33600,33664,52224,61440,17665,20738,9730,5636]⟩,
  ⟨4,[33184,33216,36352,61440,4737,9345,17153,10497]⟩,
  ⟨4,[33600,33664,52224,61440,17665,20738,9730]⟩,
  ⟨14,[15,23,225,801,1122,1412,2340]⟩,
  ⟨14,[15,23,225,801,1122,1412,2370]⟩,
  ⟨14,[15,23,225,801,1122,1412,2372]⟩,
  ⟨14,[15,23,225,801,1122,1412,2434]⟩,
  ⟨14,[15,23,225,801,1122,1412,2596]⟩,
  ⟨14,[33184,33216,36352,61440,4737,9345,17153,5378]⟩]

theorem links0288 : Linked ext0288 rows0288 := by
  unfold rows0288
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, True.intro⟩
  · exact via ⟨0,5,[2,0,0,0,0,1,1,2,3,2,1,1,1,0,2,2]⟩
      [] (by decide +kernel)
  · exact via ⟨0,4,[0,0,0,0,0,2,2,2,2,2,0,0,0,2,0,2]⟩
      [] (by decide +kernel)
  · exact via ⟨0,5,[2,2,0,0,0,0,0,1,3,3,1,1,1,2,1,1]⟩
      [] (by decide +kernel)
  · exact via ⟨0,5,[2,0,0,0,0,0,0,1,3,3,1,3,1,2,1,1]⟩
      [] (by decide +kernel)
  · exact via ⟨0,6,[4,0,0,0,0,0,0,4,2,4,2,0,2,2,2,0]⟩
      [] (by decide +kernel)
  · exact via ⟨0,5,[1,0,0,0,0,1,1,2,3,1,0,2,2,2,1,2]⟩
      [] (by decide +kernel)
  · exact via ⟨0,6,[4,0,0,0,0,0,0,4,2,4,2,0,2,2,2,0]⟩
      [] (by decide +kernel)
  · exact via ⟨5,5,[0,12,0,0,0,0,12,0,12,6,6,6,0,12,12,18]⟩
      [] (by decide +kernel)
  · exact via ⟨1,1,[0,0,0,0,0,0,0,0,3,0,3,3,0,3,3,6]⟩
      [0x1cfedcba98765432101502,
       0x1cfedcba98765431201504,
       0x1cfedcba98765413201508,
       0x1cfedcba98765143201510,
       0x7fedcba98765432101d00,
       0x6fedcba98765432102260,
       0x5fedcba98765432102302,
       0x5fedcba98765431202304,
       0x5fedcba98765413202308,
       0x5fedcba98765143202310,
       0x15fedcba98765432102901,
       0x4fedcba98765432102b00,
       0x3fedcba98765432103500,
       0x2fedcba98765432103900,
       0x1fedcba98765432105500,
       0xfedcba98765432102262,
       0xfedcba98765431202264,
       0xfedcba98765413202268,
       0xfedcba98765143202270] (by decide +kernel)
  · exact via ⟨0,6,[2,4,2,1,1,2,2,2,0,2,2,2,0,0,0,0]⟩
      [] (by decide +kernel)
  · exact via ⟨0,6,[2,2,0,0,0,1,1,2,4,2,2,0,2,0,2,2]⟩
      [] (by decide +kernel)
  · exact via ⟨0,5,[1,0,0,0,0,1,1,2,3,1,2,0,2,2,1,2]⟩
      [] (by decide +kernel)
  · exact via ⟨1,1,[3,0,0,0,0,0,0,0,3,3,3,0,0,3,3,3]⟩
      [] (by decide +kernel)
  · exact via ⟨1,1,[0,0,0,0,0,0,0,6,6,6,0,0,0,0,0,6]⟩
      [0x2fedcba98765432101502,
       0x2fedcab98765432101902,
       0xafcdeba97865432102501,
       0xafcdeab97865432102901,
       0x1fedcba98765432103500,
       0x1fedcab98765432103900,
       0xfedcba98765432102461,
       0xfedcab98765432102861] (by decide +kernel)
  · exact via ⟨0,5,[1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]⟩
      [0x14fedcba98765432100138,
       0x15fedcba98765432100158,
       0x16fedcba98765432100342,
       0x17fedcba98765432100344,
       0x18fedcba98765432100382,
       0x19fedcba98765432100438,
       0x10543210cdbae7698f0644,
       0x17fedcb57a698431020682,
       0xefedcb2431a9870650684,
       0x1c543201badce7698f0922,
       0x1dfedcba98765432100924,
       0x1efedcba98765432100942,
       0x1ffedcba98765432100944,
       0x20fedcba98765432100982,
       0x21fedcba98765432100a24,
       0x54321beadc9065f870a44,
       0x4fedcba98765432100a82,
       0x13fedc75b98a6430120c24,
       0x1c543021badce7698f1122,
       0x1dfedbca98765432101124,
       0x1efedbca98765432101142,
       0x1ffedbca98765432101144,
       0x20fedbca98765432101182,
       0x21fedbca98765432101224,
       0x5432b1eadc9065f871244,
       0x4fedbca98765432101282,
       0x13fed7c5b98a6430121424,
       0x432bae1dc0965f871824,
       0x1c540321badce7698f2122,
       0x1dfebdca98765432102124,
       0x1efebdca98765432102142,
       0x1ffebdca98765432102144,
       0x20febdca98765432102182,
       0x21febdca98765432102224,
       0x543b21eadc9065f872244,
       0x4febdca98765432102282,
       0x13fe7dc5b98a6430122424,
       0x43b2ae1dc0965f872824,
       0x43ba2e1dc0965f873024,
       0x1c504321badce7698f4122,
       0x1dfbedca98765432104124,
       0x1efbedca98765432104142,
       0x1ffbedca98765432104144,
       0x20fbedca98765432104182,
       0x21fbedca98765432104224,
       0x54b321eadc9065f874244,
       0x4fbedca98765432104282,
       0x13f7edc5b98a6430124424,
       0x4b32ae1dc0965f874824,
       0x4b3a2e1dc0965f875024,
       0x4ba32e1dc0965f876024,
       0x1c054321badce7698f8122,
       0x1dbfedca98765432108124,
       0x1ebfedca98765432108142,
       0x1fbfedca98765432108144,
       0x20bfedca98765432108182,
       0x21bfedca98765432108224,
       0x5b4321eadc9065f878244,
       0x4bfedca98765432108282,
       0x137fedc5b98a6430128424,
       0xb432ae1dc0965f878824,
       0xb43a2e1dc0965f879024,
       0xb4a32e1dc0965f87a024,
       0xba432e1dc0965f87c024] (by decide +kernel)
  · exact via ⟨0,4,[2,2,2,2,2,2,0,0,0,0,0,2,0,0,0,0]⟩
      [] (by decide +kernel)
  · exact via ⟨0,8,[6,4,4,2,2,4,2,2,2,2,0,0,0,0,0,0]⟩
      [] (by decide +kernel)
  · exact via ⟨0,4,[0,0,0,0,0,0,2,2,2,2,2,0,2,0,0,2]⟩
      [] (by decide +kernel)
  · exact via ⟨1,1,[0,0,6,0,0,0,0,6,0,6,0,0,0,0,0,0]⟩
      [0xfedcba987654321014c0,
       0x13fedcba98765432101608,
       0x13fedcba98765342101610,
       0x13fedcba98763542101620,
       0x1efebadc98765432011a01,
       0x1efedcba98765432102602] (by decide +kernel)
  · exact via ⟨0,5,[1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]⟩
      [0x2fedcba98765432100158,
       0x21543201badce7698f0584,
       0x21543210dcbae7698f0a44,
       0x543210dcbae7698f1144,
       0x542310dcbae7698f2144,
       0x524310dcbae7698f4144,
       0x254310dcbae7698f8144] (by decide +kernel)
  · exact via ⟨0,8,[6,4,4,2,2,4,2,2,2,2,0,0,0,0,0,0]⟩
      [] (by decide +kernel)
  · exact via ⟨0,6,[2,4,2,1,1,2,2,2,2,0,4,0,0,0,0,0]⟩
      [] (by decide +kernel)
  · exact via ⟨0,7,[2,1,2,0,0,0,0,0,3,2,5,2,3,0,4,2]⟩
      [] (by decide +kernel)
  · exact via ⟨0,4,[0,2,2,0,0,0,0,0,2,2,2,0,2,0,2,0]⟩
      [] (by decide +kernel)
  · exact via ⟨0,6,[0,2,2,2,0,0,1,1,2,4,2,0,2,0,2,2]⟩
      [] (by decide +kernel)
  · exact via ⟨0,4,[0,0,0,0,0,0,2,2,2,2,0,0,2,0,2,2]⟩
      [] (by decide +kernel)
  · exact via ⟨2,2,[0,7,0,7,0,0,0,7,0,0,0,7,0,0,0,0]⟩
      [] (by decide +kernel)
  · exact via ⟨0,5,[0,1,2,0,0,0,1,1,2,3,2,0,2,1,1,2]⟩
      [] (by decide +kernel)
  · exact via ⟨1,1,[0,6,0,0,0,0,0,0,0,0,0,0,6,6,0,0]⟩
      [0x5fedcba98765432101a01,
       0x4fedcba98765432104206,
       0x3fedcba9876543210420a,
       0x3fedcba98765342104212,
       0x3fedcba98763542104222,
       0x2fedcba987654321050c0,
       0x1fedcba98765432105208,
       0x1fedcba98765342105210,
       0x1fedcba98763542105220,
       0xfedcba98765432106202] (by decide +kernel)
  · exact via ⟨0,6,[2,4,2,1,1,2,2,2,2,0,2,0,2,0,0,0]⟩
      [] (by decide +kernel)
  · exact via ⟨0,5,[1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]⟩
      [0x9fedcba98765432100158,
       0x21fedcba98765432100544,
       0x8fedcba98765432100582,
       0x2dfedcba98765432100584,
       0x22fedcba89765432100644,
       0x31fedcba89765432100684,
       0x21fedcab76985431200942,
       0x22fedcab76895431200982,
       0x2dfedcab76985431200a42,
       0x8fedcab76985431200a44,
       0x31fedcab76895431200a82,
       0x1543d2b1c0ea769f81142,
       0x1543db20e1ca76f981144,
       0xfedcba98765432101182,
       0xfedcab76985431201244,
       0x154d32b1c0ea769f82142,
       0x154d3b20e1ca76f982144,
       0xfecdba98765432102182,
       0xfecdab76985431202244,
       0x15d432b1c0ea769f84142,
       0x15d43b20e1ca76f984144,
       0xfcedba98765432104182,
       0xfcedab76985431204244,
       0x1d5432b1c0ea769f88142,
       0x1d543b20e1ca76f988144,
       0xcfedba98765432108182,
       0xcfedab76985431208244] (by decide +kernel)
  · exact via ⟨0,7,[5,4,4,2,2,3,1,1,2,2,0,0,0,0,0,0]⟩
      [] (by decide +kernel)

theorem merge0288
    (h0032 : Frontier rows0032)
    (h0256 : Frontier rows0256) : Frontier rows0288 := by
  refine extend ?_ links0288
  unfold ext0288
  refine put (fetch h0032 5 rfl) ?_
  refine put (fetch h0032 23 rfl) ?_
  refine put (fetch h0256 7 rfl) ?_
  refine put (fetch h0256 8 rfl) ?_
  refine put (fetch h0256 10 rfl) ?_
  refine put (fetch h0256 11 rfl) ?_
  refine put (fetch h0256 15 rfl) ?_
  refine put (fetch h0256 16 rfl) ?_
  refine put (fetch h0256 17 rfl) ?_
  refine put (fetch h0256 18 rfl) ?_
  refine put (fetch h0256 19 rfl) ?_
  refine put (fetch h0256 20 rfl) ?_
  refine put (fetch h0256 22 rfl) ?_
  refine put (fetch h0256 24 rfl) ?_
  refine put (fetch h0256 25 rfl) ?_
  refine put (fetch h0256 26 rfl) ?_
  refine put (fetch h0256 27 rfl) ?_
  refine put (fetch h0256 28 rfl) ?_
  refine put (fetch h0256 29 rfl) ?_
  refine put (fetch h0256 30 rfl) ?_
  refine put (fetch h0256 31 rfl) ?_
  exact noItems

end Eight.Table
