module

public import Lemma040.EightTable

@[expose] public section

namespace Eight.Table
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 12000000

def ext1472 : List Pos := [⟨14,[33184,33216,36352,61440,4737,8834,4868,9473]⟩,
  ⟨14,[15,23,225,801,1122,6180,2434]⟩,
  ⟨14,[15,51,197,785,1112,1316,2196]⟩,
  ⟨14,[15,51,197,785,1346,3092,420]⟩,
  ⟨14,[15,51,197,1793,344,308]⟩,
  ⟨14,[15,51,197,1793,344,354]⟩,
  ⟨14,[15,51,197,1793,344,356]⟩,
  ⟨14,[15,51,197,1793,344,360]⟩,
  ⟨14,[15,51,197,1793,344,418]⟩,
  ⟨14,[15,51,197,1793,344,424]⟩,
  ⟨14,[15,51,197,1793,344,564]⟩,
  ⟨14,[15,51,197,1793,344,594]⟩,
  ⟨14,[15,51,197,1793,344,600]⟩,
  ⟨14,[15,51,197,1793,344,610]⟩,
  ⟨14,[15,51,197,1793,344,612]⟩,
  ⟨14,[15,51,197,1793,344,616]⟩,
  ⟨14,[15,51,197,1793,344,680]⟩,
  ⟨14,[15,51,197,1793,344,788]⟩,
  ⟨14,[15,51,197,1793,344,804]⟩,
  ⟨14,[15,51,197,1793,344,1556]⟩,
  ⟨14,[15,51,197,1793,344,2324]⟩,
  ⟨14,[15,51,197,1793,344,2340,616]⟩,
  ⟨14,[15,51,197,1793,344,2340,680]⟩,
  ⟨14,[15,51,197,1793,344,2340,834]⟩,
  ⟨14,[15,51,197,1793,344,2340,2580]⟩,
  ⟨14,[35104,33216,36352,61440,4865,8800,10369,6210]⟩,
  ⟨14,[35104,33216,36352,61440,4865,8800,10369,17056]⟩,
  ⟨14,[35104,33216,36352,61440,4865,8800,10369,18497]⟩,
  ⟨14,[35104,33216,36352,61440,4865,8800,10369,19008]⟩,
  ⟨4,[35104,33216,36352,61440,4865,8800,10369]⟩,
  ⟨14,[32824,33216,36352,61440,4680,9288,17032,5264]⟩,
  ⟨14,[15,51,197,1793,344,2340,4628]⟩,
  ⟨4,[15,51,197,1793,344,2340]⟩,
  ⟨14,[15,51,197,1793,344,2580,356]⟩,
  ⟨14,[15,51,197,1793,344,2580,402]⟩,
  ⟨14,[15,51,197,1793,344,2580,408]⟩,
  ⟨14,[15,51,197,1793,344,2580,420]⟩,
  ⟨14,[15,51,197,1793,344,2580,610]⟩,
  ⟨14,[15,51,197,1793,344,2580,658]⟩,
  ⟨14,[15,51,197,1793,344,2580,706]⟩,
  ⟨14,[15,51,197,1793,344,2580,804]⟩,
  ⟨14,[15,51,197,1793,344,2580,834]⟩,
  ⟨14,[15,51,197,1793,344,2580,898]⟩,
  ⟨14,[15,51,197,1793,344,2580,1076]⟩,
  ⟨14,[15,51,197,1793,344,2580,1112]⟩,
  ⟨14,[15,51,197,1793,344,2580,1124]⟩,
  ⟨14,[15,51,197,1793,344,2580,1170]⟩,
  ⟨14,[15,51,197,1793,344,2580,1176]⟩,
  ⟨14,[15,51,197,1793,344,2580,1316]⟩,
  ⟨14,[15,51,197,1793,344,2580,1602]⟩]

theorem links1472 : Linked ext1472 rows1472 := by
  unfold rows1472
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, True.intro⟩
  · exact via ⟨0,6,[4,4,2,2,2,2,2,0,2,0,0,2,0,0,0,0]⟩
      [] (by decide +kernel)
  · exact via ⟨0,6,[4,4,2,2,2,2,2,0,0,2,0,2,0,0,0,0]⟩
      [] (by decide +kernel)
  · exact via ⟨0,5,[2,2,2,1,3,2,1,0,1,1,1,2,0,0,0,0]⟩
      [] (by decide +kernel)
  · exact via ⟨0,4,[1,0,0,0,0,1,2,1,2,1,1,1,1,1,1,1]⟩
      [] (by decide +kernel)
  · exact via ⟨0,4,[1,1,0,0,0,1,2,1,1,1,0,2,1,1,1,1]⟩
      [] (by decide +kernel)
  · exact via ⟨0,4,[1,0,0,0,0,1,2,2,1,1,0,2,1,1,1,1]⟩
      [] (by decide +kernel)
  · exact via ⟨0,4,[1,0,0,0,0,1,2,1,1,1,1,2,1,1,1,1]⟩
      [] (by decide +kernel)
  · exact via ⟨0,6,[2,0,0,0,0,1,4,2,3,1,1,2,0,2,2,2]⟩
      [] (by decide +kernel)
  · exact via ⟨0,4,[1,0,0,0,0,1,1,1,1,1,1,2,1,1,1,2]⟩
      [] (by decide +kernel)
  · exact via ⟨1,1,[3,0,0,0,0,0,3,0,0,3,0,0,3,3,3,0]⟩
      [0x23fced867ba95432101460,
       0x5fedcba98765432101540,
       0x4fedcba98765432101842,
       0x4fedcba98765431201844,
       0x4fedcba98765413201848,
       0x4fedcba98765143201850,
       0x3fedcba987654321018c0,
       0x2590c8baf65de432171a80,
       0x2fedcba98765432101c40,
       0x24fcde876ba95432102501,
       0x1fedcba98765432102540,
       0x24fedcba98765432102881,
       0x1fcde876ba95432102a80,
       0xfedcba98765432103880,
       0x23fdecba986754321042a0,
       0x4fcde876ba95432104302,
       0x4fcde876ba95431204304,
       0x4fcde876ba95413204308,
       0x4fcde876ba95143204310,
       0x2fcde876ba95432104380,
       0x2598c065dbafe432174540,
       0x3fcde876ba95432104700,
       0x5fcde876ba95432104a80,
       0xfcde876ba95432106500] (by decide +kernel)
  · exact via ⟨0,7,[4,2,5,2,3,0,2,2,2,1,0,1,2,0,0,0]⟩
      [] (by decide +kernel)
  · exact via ⟨0,6,[0,0,0,0,0,4,2,2,2,4,0,2,2,2,0,2]⟩
      [] (by decide +kernel)
  · exact via ⟨0,4,[0,1,0,0,0,1,2,2,2,1,0,1,1,1,0,2]⟩
      [] (by decide +kernel)
  · exact via ⟨0,6,[0,2,0,0,0,1,4,2,3,1,1,2,2,2,0,2]⟩
      [] (by decide +kernel)
  · exact via ⟨0,5,[0,1,0,0,0,2,3,2,2,2,0,1,1,1,1,2]⟩
      [] (by decide +kernel)
  · exact via ⟨0,5,[0,1,0,0,0,1,3,2,3,1,1,1,1,1,1,2]⟩
      [] (by decide +kernel)
  · exact via ⟨2,2,[3,3,0,0,0,0,6,3,3,6,3,3,6,3,0,3]⟩
      [0x4fedcba987654321012a0,
       0x109bafc2871d0436e51304,
       0x109bafc2871d0463e51308,
       0x109bafc2871d0643e51310,
       0x4fedc876ba95432011460,
       0x2e354f9e76dac210b814a0,
       0x109baf71dc2804365e1844,
       0x109baf71dc2804635e1848,
       0x109baf71dc2806435e1850,
       0x3fedcba98765432102302,
       0x29fedc876ba95432012502,
       0x2fedcba98765432102540,
       0x3fedc876ba95432012841,
       0x29fedcba98765432102881,
       0x2fedc876ba95432012a80,
       0x39abfd5680c1432e73500,
       0x39abf80cd5614327e3880,
       0x1fedcba98765432104260,
       0xbfedc876ba95432014302,
       0xfedcba98765432104540,
       0xbfedcba98765432104841,
       0xfedc876ba95432014a80] (by decide +kernel)
  · exact via ⟨0,5,[2,2,2,1,3,2,1,0,1,1,1,1,1,0,0,0]⟩
      [] (by decide +kernel)
  · exact via ⟨0,5,[1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]⟩
      [0x33fedcba98765432100164,
       0x34fedcba98765432100192,
       0x35fedcba98765432100198,
       0x36fedcba987654321001a4,
       0x37fedcba98765432100262,
       0x15fedc9b4a315860720264,
       0x27fedcba89764532100268,
       0x38fedcba98765432100292,
       0x29fedc7b2534a016980298,
       0x28fedcba896745321002a8,
       0x39fedcba987654321002c2,
       0x3afedcba98765432100324,
       0x3bfedcba98765432100342,
       0x3cfedcba98765432100382,
       0x3dfedcba98765432100434,
       0x38fedca386b25079140452,
       0x3efedcba98765432100458,
       0x3ffedcba98765432100464,
       0x40fedcba98765432100492,
       0x14fedc958a13b460720494,
       0x41fedcba98765432100498,
       0x42fedcba98765432100524,
       0x43fedcba98765432100642,
       0x2afedcba98765432100924,
       0x11fedcba98765432100942,
       0x2f43210ecd76a958bf0982,
       0x10fedcba98765432100a42,
       0xffedcba98765432100c14,
       0x843210ceda9765b8f0c42,
       0x7fedcba98765432101114,
       0x31fedbca98765432101124,
       0x13fed43c2b98a170651214,
       0x143201ecda9765b8f1242,
       0xfedcba98765432101414,
       0x7fecdba98765432102114,
       0x31febdca98765432102124,
       0x13fe4d3c2b98a170652214,
       0x143021ecda9765b8f2242,
       0xfecdba98765432102414,
       0x7fcedba98765432104114,
       0x31fbedca98765432104124,
       0x13f4ed3c2b98a170654214,
       0x140321ecda9765b8f4242,
       0xfcedba98765432104414,
       0x7cfedba98765432108114,
       0x31bfedca98765432108124,
       0x134fed3c2b98a170658214,
       0x104321ecda9765b8f8242,
       0xcfedba98765432108414] (by decide +kernel)
  · exact via ⟨0,5,[1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]⟩
      [0x17fedcba98765432100134,
       0x18fedcba98765432100162,
       0x19fedcba98765432100164,
       0x1afedcba98765432100168,
       0x19fedcba98547631200192,
       0x18fedcba98547631200194,
       0x1afedcba98547631200198,
       0x1bfedcba987654321001a2,
       0x1bfedcba985476312001a4,
       0x1cfedcba987654321001a8,
       0x17fedcba985476312001c2,
       0x1dfedcba98765432100234,
       0x1efedcba98765432100252,
       0x1efedcba98547631200254,
       0x1ffedcba98765432100258,
       0x20fedcba98765432100262,
       0x21fedcba98765432100264,
       0x22fedcba98765432100268,
       0x21fedcba98547631200292,
       0x20fedcba98547631200294,
       0x22fedcba98547631200298,
       0x23fedcba987654321002a8,
       0x1dfedcba985476312002c2,
       0x24fedcba98765432100314,
       0x25fedcba98765432100324,
       0x24fedcba98547631200342,
       0x25fedcba98547631200382,
       0x1dfedcb9a8765432100434,
       0x1efedcb9a8765432100452,
       0x1efedcb9a8547631200454,
       0x1ffedcb9a8765432100458,
       0x20fedcb9a8765432100462,
       0x21fedcb9a8765432100464,
       0x22fedcb9a8765432100468,
       0x21fedcb9a8547631200492,
       0x20fedcb9a8547631200494,
       0x22fedcb9a8547631200498,
       0x23fedcb9a87654321004a8,
       0x1dfedcb9a85476312004c2,
       0x24fedcb9a8765432100514,
       0x25fedcb9a8765432100524,
       0x24fedcb9a8547631200542,
       0x25fedcb9a8547631200582,
       0x26fedcba98765432100614,
       0x26fedcba98547631200642,
       0x27fedcba98765432100914,
       0x33fedcba98765432100924,
       0x27fedcba98547631200942,
       0x33fedcba98547631200982,
       0xfedcba98765432100a14,
       0xfedcba98547631200a42,
       0xfedcb9a8765432100c14,
       0xfedcb9a8547631200c42,
       0x27fedbca98765432101114,
       0x33fedbca98765432101124,
       0x27fedbca98547631201142,
       0x33fedbca98547631201182,
       0xfedbca98765432101214,
       0xfedbca98547631201242,
       0xfedbc9a8765432101414,
       0xfedbc9a8547631201442,
       0x27febdca98765432102114,
       0x33febdca98765432102124,
       0x27febdca98547631202142,
       0x33febdca98547631202182,
       0xfebdca98765432102214,
       0xfebdca98547631202242,
       0xfebdc9a8765432102414,
       0xfebdc9a8547631202442,
       0x27fbedca98765432104114,
       0x33fbedca98765432104124,
       0x27fbedca98547631204142,
       0x33fbedca98547631204182,
       0xfbedca98765432104214,
       0xfbedca98547631204242,
       0xfbedc9a8765432104414,
       0xfbedc9a8547631204442,
       0x27bfedca98765432108114,
       0x33bfedca98765432108124,
       0x27bfedca98547631208142,
       0x33bfedca98547631208182,
       0xbfedca98765432108214,
       0xbfedca98547631208242,
       0xbfedc9a8765432108414,
       0xbfedc9a8547631208442] (by decide +kernel)
  · exact via ⟨0,6,[4,3,2,1,2,2,1,1,2,2,2,0,0,0,0,0]⟩
      [] (by decide +kernel)
  · exact via ⟨0,7,[5,3,3,1,2,2,2,2,2,2,2,0,0,0,0,0]⟩
      [] (by decide +kernel)
  · exact via ⟨0,7,[5,3,3,1,2,2,2,2,2,2,2,0,0,0,0,0]⟩
      [] (by decide +kernel)
  · exact via ⟨0,6,[4,2,3,1,1,1,2,2,2,2,2,0,0,0,0,0]⟩
      [] (by decide +kernel)
  · exact via ⟨0,6,[4,3,2,1,2,2,1,1,2,2,2,0,0,0,0,0]⟩
      [] (by decide +kernel)
  · exact via ⟨0,7,[5,3,3,1,2,2,2,2,2,2,2,0,0,0,0,0]⟩
      [] (by decide +kernel)
  · exact via ⟨0,7,[5,3,3,1,2,2,2,2,2,2,2,0,0,0,0,0]⟩
      [] (by decide +kernel)
  · exact via ⟨0,6,[4,3,2,1,2,2,1,1,2,2,2,0,0,0,0,0]⟩
      [] (by decide +kernel)
  · exact via ⟨0,6,[4,2,3,1,1,1,2,2,2,2,2,0,0,0,0,0]⟩
      [] (by decide +kernel)
  · exact via ⟨0,6,[4,3,2,1,2,2,1,1,2,2,2,0,0,0,0,0]⟩
      [] (by decide +kernel)
  · exact via ⟨0,6,[4,3,2,1,2,2,1,1,2,2,2,0,0,0,0,0]⟩
      [] (by decide +kernel)
  · exact via ⟨0,6,[4,4,2,2,2,2,2,0,2,0,0,2,0,0,0,0]⟩
      [] (by decide +kernel)

theorem merge1472
    (h0320 : Frontier rows0320)
    (h1120 : Frontier rows1120)
    (h1184 : Frontier rows1184)
    (h1376 : Frontier rows1376)
    (h1408 : Frontier rows1408)
    (h1440 : Frontier rows1440) : Frontier rows1472 := by
  refine extend ?_ links1472
  unfold ext1472
  refine put (fetch h0320 20 rfl) ?_
  refine put (fetch h0320 31 rfl) ?_
  refine put (fetch h1120 24 rfl) ?_
  refine put (fetch h1184 21 rfl) ?_
  refine put (fetch h1376 16 rfl) ?_
  refine put (fetch h1376 17 rfl) ?_
  refine put (fetch h1376 18 rfl) ?_
  refine put (fetch h1376 19 rfl) ?_
  refine put (fetch h1376 20 rfl) ?_
  refine put (fetch h1376 21 rfl) ?_
  refine put (fetch h1376 22 rfl) ?_
  refine put (fetch h1376 23 rfl) ?_
  refine put (fetch h1376 24 rfl) ?_
  refine put (fetch h1376 25 rfl) ?_
  refine put (fetch h1376 26 rfl) ?_
  refine put (fetch h1376 27 rfl) ?_
  refine put (fetch h1376 28 rfl) ?_
  refine put (fetch h1376 29 rfl) ?_
  refine put (fetch h1376 30 rfl) ?_
  refine put (fetch h1376 31 rfl) ?_
  refine put (fetch h1408 0 rfl) ?_
  refine put (fetch h1408 8 rfl) ?_
  refine put (fetch h1408 10 rfl) ?_
  refine put (fetch h1408 11 rfl) ?_
  refine put (fetch h1408 15 rfl) ?_
  refine put (fetch h1408 19 rfl) ?_
  refine put (fetch h1408 28 rfl) ?_
  refine put (fetch h1408 30 rfl) ?_
  refine put (fetch h1408 31 rfl) ?_
  refine put (fetch h1440 3 rfl) ?_
  refine put (fetch h1440 6 rfl) ?_
  refine put (fetch h1440 13 rfl) ?_
  refine put (fetch h1440 14 rfl) ?_
  refine put (fetch h1440 15 rfl) ?_
  refine put (fetch h1440 16 rfl) ?_
  refine put (fetch h1440 17 rfl) ?_
  refine put (fetch h1440 18 rfl) ?_
  refine put (fetch h1440 19 rfl) ?_
  refine put (fetch h1440 20 rfl) ?_
  refine put (fetch h1440 21 rfl) ?_
  refine put (fetch h1440 22 rfl) ?_
  refine put (fetch h1440 23 rfl) ?_
  refine put (fetch h1440 24 rfl) ?_
  refine put (fetch h1440 25 rfl) ?_
  refine put (fetch h1440 26 rfl) ?_
  refine put (fetch h1440 27 rfl) ?_
  refine put (fetch h1440 28 rfl) ?_
  refine put (fetch h1440 29 rfl) ?_
  refine put (fetch h1440 30 rfl) ?_
  refine put (fetch h1440 31 rfl) ?_
  exact noItems

end Eight.Table
