module

public import Lemma040.EightTable

@[expose] public section

namespace Eight.Table
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 12000000

def ext0320 : List Pos := [⟨14,[15,23,225,353,1570,2596,898]⟩,
  ⟨14,[33600,33664,52224,61440,17665,5634,5636,16646]⟩,
  ⟨4,[33600,33664,52224,61440,17665,5634,5636]⟩,
  ⟨14,[15,23,225,801,1122,1316,2434]⟩,
  ⟨14,[15,23,225,801,1122,1348,2340]⟩,
  ⟨14,[15,23,225,801,1122,1348,2628]⟩,
  ⟨4,[33600,33664,52224,61440,17665,20738,9730]⟩,
  ⟨14,[15,23,225,801,1122,1412,2340]⟩,
  ⟨14,[15,23,225,801,1122,1412,2370]⟩,
  ⟨14,[15,23,225,801,1122,1412,2372]⟩,
  ⟨4,[33184,33216,36352,61440,4737,9345,17153]⟩,
  ⟨4,[33600,33664,52224,61440,17665,20738,5636]⟩,
  ⟨14,[15,23,225,801,1122,2340,1410]⟩,
  ⟨14,[33600,33664,52224,61440,17665,5378,5636,16906]⟩,
  ⟨4,[33600,33664,52224,61440,17665,5378,5636]⟩,
  ⟨14,[15,23,225,801,1122,2340,4482]⟩,
  ⟨14,[15,23,225,801,1122,2370,312]⟩]

theorem links0320 : Linked ext0320 rows0320 := by
  unfold rows0320
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, True.intro⟩
  · exact via ⟨0,8,[6,4,4,2,2,4,2,2,2,2,0,0,0,0,0,0]⟩
      [] (by decide +kernel)
  · exact via ⟨0,7,[2,3,2,0,0,3,5,2,2,2,1,2,2,0,0,0]⟩
      [] (by decide +kernel)
  · exact via ⟨0,5,[1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]⟩
      [0x12fedcba98765432100138,
       0x12fedc97b8a56432010158,
       0x1fedcba98765432100258,
       0x6fedc79a6b58431020344,
       0xafedcba98765432100584,
       0x1fedc97b8a56432010838,
       0x6fedcab76985431200924,
       0x9fedcab67985431200a24,
       0x9fedc69a7b58431020a44,
       0x105432db1c0ea769f81124,
       0x10543210dcbae7698f1144,
       0xfedcba98765432101244,
       0xfedc97b8a56432011824,
       0x105423db1c0ea769f82124,
       0x10542310dcbae7698f2144,
       0xfecdba98765432102244,
       0xfecd97b8a56432012824,
       0x105243db1c0ea769f84124,
       0x10524310dcbae7698f4144,
       0xfcedba98765432104244,
       0xfced97b8a56432014824,
       0x102543db1c0ea769f88124,
       0x10254310dcbae7698f8144,
       0xcfedba98765432108244,
       0xcfed97b8a56432018824] (by decide +kernel)
  · exact via ⟨0,7,[5,4,4,2,2,3,1,1,2,2,0,0,0,0,0,0]⟩
      [] (by decide +kernel)
  · exact via ⟨0,8,[6,4,4,2,2,4,2,2,2,2,0,0,0,0,0,0]⟩
      [] (by decide +kernel)
  · exact via ⟨0,8,[6,4,4,2,2,4,2,2,2,2,0,0,0,0,0,0]⟩
      [] (by decide +kernel)
  · exact via ⟨0,6,[4,2,2,1,1,4,2,2,2,2,0,0,0,0,0,0]⟩
      [] (by decide +kernel)
  · exact via ⟨0,6,[2,4,2,1,1,2,2,2,2,0,4,0,0,0,0,0]⟩
      [] (by decide +kernel)
  · exact via ⟨0,4,[2,2,2,2,2,2,0,0,0,0,0,2,0,0,0,0]⟩
      [] (by decide +kernel)
  · exact via ⟨0,5,[2,3,2,1,1,2,2,1,1,0,2,1,0,0,0,0]⟩
      [] (by decide +kernel)
  · exact via ⟨0,6,[2,4,2,1,1,2,2,2,0,2,2,2,0,0,0,0]⟩
      [] (by decide +kernel)
  · exact via ⟨0,6,[2,2,4,1,1,2,2,0,2,0,2,4,0,0,0,0]⟩
      [] (by decide +kernel)
  · exact via ⟨0,6,[2,4,2,1,1,2,2,2,2,0,2,0,2,0,0,0]⟩
      [] (by decide +kernel)
  · exact via ⟨0,7,[2,1,4,0,0,3,5,2,2,2,1,2,2,0,0,0]⟩
      [] (by decide +kernel)
  · exact via ⟨0,6,[2,2,4,1,1,2,2,0,2,0,2,2,2,0,0,0]⟩
      [] (by decide +kernel)
  · exact via ⟨0,4,[1,1,1,0,0,0,0,0,1,2,2,1,1,1,2,1]⟩
      [] (by decide +kernel)
  · exact via ⟨1,1,[0,3,3,0,0,0,0,0,0,0,0,0,3,3,3,0]⟩
      [] (by decide +kernel)
  · exact via ⟨1,1,[0,6,0,0,0,0,0,0,0,6,0,0,6,0,0,0]⟩
      [0x12fedcba98765432101604,
       0x128e210a9f76543dcb2602,
       0x1fedcba98765432102604,
       0xfedcba987654321024c4] (by decide +kernel)
  · exact via ⟨0,6,[3,1,2,0,0,4,2,1,2,2,1,2,2,0,0,0]⟩
      [] (by decide +kernel)
  · exact via ⟨0,7,[1,2,2,0,0,0,0,3,2,5,2,2,3,2,0,2]⟩
      [] (by decide +kernel)
  · exact via ⟨0,6,[2,0,2,0,0,1,1,2,4,2,2,0,2,2,0,2]⟩
      [] (by decide +kernel)
  · exact via ⟨1,1,[0,2,2,0,0,0,0,0,2,4,2,0,2,2,2,2]⟩
      [] (by decide +kernel)
  · exact via ⟨1,1,[0,0,3,0,0,0,0,0,3,3,0,0,3,3,3,3]⟩
      [0xfedcba98765432101462] (by decide +kernel)
  · exact via ⟨1,1,[0,3,0,0,0,0,0,0,0,6,3,3,0,3,0,3]⟩
      [0x3fedcba98765432101502,
       0x3fedcab98765432101902,
       0x2fedcba98765432102501,
       0x2fedcab98765432102901,
       0x2492ca31e8f76540db3500,
       0x2492ca13e8f76540db3900,
       0xfedcba9876543210448c,
       0xfedcba98765342104494,
       0xfedcab9876543210488c,
       0xfedcab98765342104894] (by decide +kernel)
  · exact via ⟨0,5,[1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]⟩
      [0x14fedcba98765432100138,
       0x13fedcba98765432100158,
       0x12fedcba98765432100258,
       0x11fedcba98765432100382,
       0x10fedcba98765432100582,
       0x21fedcba98765432100584,
       0x1bfedcba67985431200624,
       0x1dfedcba89765432100644,
       0x224321bedac9065f870684,
       0xffedcba98765432100838,
       0xefedcba98765432100982,
       0x1e543210cdbae7698f0a22,
       0x24fedcab67985431200a24,
       0x1ffedc697ab58431020a42,
       0x18fedc6b87a59430210a44,
       0xdfedcba98765432100a82,
       0xcfedcba98765432100c24,
       0x23543120dcbae7698f1122,
       0x26543bd20e1ca76f981124,
       0x26543120dcbae7698f1142,
       0x1a543210dcbae7698f1144,
       0xbfedcba98765432101182,
       0x27fedacb67985431201224,
       0x16fedbca89765432101242,
       0xafedcba98765432101244,
       0x9fedcba98765432101424,
       0x6543210dcbae7698f1822,
       0x5fedcba98765432101824,
       0x23541320dcbae7698f2122,
       0x2654b3d20e1ca76f982124,
       0x26541320dcbae7698f2142,
       0x1a542310dcbae7698f2144,
       0xbfecdba98765432102182,
       0x27feadcb67985431202224,
       0x16febdca89765432102242,
       0xafecdba98765432102244,
       0x9fecdba98765432102424,
       0x6542310dcbae7698f2822,
       0x5fecdba98765432102824,
       0x43bae21d0c965f873024,
       0x23514320dcbae7698f4122,
       0x265b43d20e1ca76f984124,
       0x26514320dcbae7698f4142,
       0x1a524310dcbae7698f4144,
       0xbfcedba98765432104182,
       0x27faedcb67985431204224,
       0x16fbedca89765432104242,
       0xafcedba98765432104244,
       0x9fcedba98765432104424,
       0x6524310dcbae7698f4822,
       0x5fcedba98765432104824,
       0x4b3ae21d0c965f875024,
       0x4ba3e21d0c965f876024,
       0x23154320dcbae7698f8122,
       0x26b543d20e1ca76f988124,
       0x26154320dcbae7698f8142,
       0x1a254310dcbae7698f8144,
       0xbcfedba98765432108182,
       0x27afedcb67985431208224,
       0x16bfedca89765432108242,
       0xacfedba98765432108244,
       0x9cfedba98765432108424,
       0x6254310dcbae7698f8822,
       0x5cfedba98765432108824,
       0xb43ae21d0c965f879024,
       0xb4a3e21d0c965f87a024,
       0xba43e21d0c965f87c024] (by decide +kernel)
  · exact via ⟨0,6,[2,4,2,1,1,2,2,2,2,0,2,2,0,0,0,0]⟩
      [] (by decide +kernel)
  · exact via ⟨0,6,[4,2,2,1,1,4,2,2,2,2,0,0,0,0,0,0]⟩
      [] (by decide +kernel)
  · exact via ⟨0,5,[2,3,2,1,1,2,2,1,1,0,2,1,0,0,0,0]⟩
      [] (by decide +kernel)
  · exact via ⟨0,5,[1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]⟩
      [0x1fedcba98765432100344,
       0x21fedc75b98a6430120584,
       0x21fedc759b8a6430120684,
       0x10fedcba98765432100944,
       0xfedcba98765432100982,
       0x10fedcba89765432100a44,
       0xfedcba89765432100a82,
       0xdfedbca98765432101144,
       0xdfedbca89765432101244,
       0xdfebdca98765432102144,
       0xdfebdca89765432102244,
       0xdfbedca98765432104144,
       0xdfbedca89765432104244,
       0xdbfedca98765432108144,
       0xdbfedca89765432108244] (by decide +kernel)
  · exact via ⟨0,5,[1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]⟩
      [0xb543210dcbae7698f0944,
       0xb543210cdbae7698f0a44,
       0xb543120dcbae7698f1144,
       0xb543120cdbae7698f1244] (by decide +kernel)
  · exact via ⟨0,6,[4,2,2,1,1,4,2,2,2,2,0,0,0,0,0,0]⟩
      [] (by decide +kernel)
  · exact via ⟨0,6,[2,4,2,1,1,2,2,2,2,0,2,2,0,0,0,0]⟩
      [] (by decide +kernel)

theorem merge0320
    (h0032 : Frontier rows0032)
    (h0224 : Frontier rows0224)
    (h0256 : Frontier rows0256)
    (h0288 : Frontier rows0288) : Frontier rows0320 := by
  refine extend ?_ links0320
  unfold ext0320
  refine put (fetch h0032 17 rfl) ?_
  refine put (fetch h0032 22 rfl) ?_
  refine put (fetch h0032 25 rfl) ?_
  refine put (fetch h0224 30 rfl) ?_
  refine put (fetch h0256 8 rfl) ?_
  refine put (fetch h0256 11 rfl) ?_
  refine put (fetch h0256 25 rfl) ?_
  refine put (fetch h0256 26 rfl) ?_
  refine put (fetch h0256 27 rfl) ?_
  refine put (fetch h0256 28 rfl) ?_
  refine put (fetch h0288 8 rfl) ?_
  refine put (fetch h0288 18 rfl) ?_
  refine put (fetch h0288 21 rfl) ?_
  refine put (fetch h0288 24 rfl) ?_
  refine put (fetch h0288 28 rfl) ?_
  refine put (fetch h0288 29 rfl) ?_
  refine put (fetch h0288 31 rfl) ?_
  exact noItems

end Eight.Table
