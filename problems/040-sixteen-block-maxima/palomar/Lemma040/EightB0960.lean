module

public import Lemma040.EightTable

@[expose] public section

namespace Eight.Table
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 12000000

def ext0960 : List Pos := [⟨13,[15,23,225,354,184]⟩,
  ⟨13,[15,23,225,354,676,408]⟩,
  ⟨3,[15,23,225,354,676]⟩,
  ⟨13,[15,23,225,354,900,184]⟩,
  ⟨13,[15,51,197,338,232]⟩,
  ⟨3,[15,51,197,338,408,804]⟩,
  ⟨3,[15,51,197,338,408]⟩,
  ⟨13,[15,51,197,338,424,600]⟩,
  ⟨13,[15,51,197,338,424,660]⟩,
  ⟨3,[15,51,197,338,424]⟩,
  ⟨13,[15,51,197,338,600]⟩,
  ⟨13,[15,51,197,338,616]⟩,
  ⟨3,[15,51,197,338,664,804]⟩,
  ⟨13,[15,51,197,338,664,1128]⟩,
  ⟨3,[15,51,197,338,664]⟩,
  ⟨13,[15,51,197,338,1556,616]⟩,
  ⟨13,[15,51,197,344,180]⟩,
  ⟨13,[15,51,197,344,184]⟩,
  ⟨13,[15,51,197,344,424]⟩,
  ⟨13,[15,51,197,344,564]⟩,
  ⟨13,[15,51,197,344,616]⟩,
  ⟨13,[15,51,197,344,680]⟩,
  ⟨13,[15,51,197,344,788]⟩,
  ⟨13,[15,51,197,344,804,184]⟩]

theorem links0960 : Linked ext0960 rows0960 := by
  unfold rows0960
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, True.intro⟩
  · exact via ⟨0,5,[3,3,3,1,2,2,2,2,0,0,0,0,0,0,0,0]⟩
      [] (by decide +kernel)
  · exact via ⟨0,6,[4,4,4,2,2,2,2,2,0,0,0,0,0,0,0,0]⟩
      [] (by decide +kernel)
  · exact via ⟨0,6,[4,2,4,2,0,2,2,2,2,2,0,0,0,0,0,0]⟩
      [] (by decide +kernel)
  · exact via ⟨0,6,[4,2,4,2,0,2,2,2,2,2,0,0,0,0,0,0]⟩
      [] (by decide +kernel)
  · exact via ⟨0,6,[2,2,2,4,4,0,2,2,2,2,0,0,0,0,0,0]⟩
      [] (by decide +kernel)
  · exact via ⟨0,6,[4,2,4,2,0,2,2,2,2,2,0,0,0,0,0,0]⟩
      [] (by decide +kernel)
  · exact via ⟨0,5,[3,3,2,2,1,1,2,2,0,2,0,0,0,0,0,0]⟩
      [] (by decide +kernel)
  · exact via ⟨0,6,[4,4,2,2,2,2,0,2,2,2,0,0,0,0,0,0]⟩
      [] (by decide +kernel)
  · exact via ⟨0,6,[2,2,2,4,2,2,4,0,2,0,2,0,0,0,0,0]⟩
      [] (by decide +kernel)
  · exact via ⟨0,4,[2,2,2,2,1,1,1,1,1,0,1,0,0,0,0,0]⟩
      [] (by decide +kernel)
  · exact via ⟨0,6,[4,4,2,2,2,2,2,0,2,0,2,0,0,0,0,0]⟩
      [] (by decide +kernel)
  · exact via ⟨0,6,[4,4,4,2,2,2,2,2,0,0,0,0,0,0,0,0]⟩
      [] (by decide +kernel)
  · exact via ⟨0,6,[2,2,2,4,4,0,2,2,2,2,0,0,0,0,0,0]⟩
      [] (by decide +kernel)
  · exact via ⟨0,6,[4,2,4,2,0,2,2,2,2,2,0,0,0,0,0,0]⟩
      [] (by decide +kernel)
  · exact via ⟨0,4,[2,2,2,2,1,1,1,1,1,0,0,1,0,0,0,0]⟩
      [] (by decide +kernel)
  · exact via ⟨0,5,[1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]⟩
      [0x3fedcba987654321000b8,
       0x3fedcb9a85476312000e8,
       0x2fedcba98765432100298,
       0x1fedcba987654321002a8,
       0x2fedcb9a8547631200468,
       0x1fedcb9a85476312004a8,
       0xfedcba987654321008a8,
       0xfedbca987654321010a8,
       0xfebdca987654321020a8,
       0xfbedca987654321040a8,
       0xbfedca987654321080a8] (by decide +kernel)
  · exact via ⟨0,6,[4,2,4,2,0,2,2,2,2,2,0,0,0,0,0,0]⟩
      [] (by decide +kernel)
  · exact via ⟨0,4,[2,2,2,2,1,1,1,1,1,0,1,0,0,0,0,0]⟩
      [] (by decide +kernel)
  · exact via ⟨0,5,[1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]⟩
      [0x5fedcba89675432100298,
       0x1fedcba987654321002a8,
       0xfedcba987654321004a8] (by decide +kernel)
  · exact via ⟨0,5,[1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]⟩
      [0x2afedcba987654321000b8,
       0x12fedcba987654321000e2,
       0x11fedcba987654321000e8,
       0x18fedcba98675432100192,
       0x16fedcba92438107650198,
       0x1bfedcba976823540101a2,
       0x10fedcba987654321001a8,
       0x2afedcba921086753401c2,
       0x1bfedcba58943167020252,
       0x14fedcba43928107650258,
       0x1afedcba27930586140262,
       0xffedcba98765432100268,
       0x1ffedcba89675432100292,
       0xefedcba98765432100298,
       0xdfedcba987654321002a8,
       0xcfedcba987654321002c2,
       0x10fedcba10924675380342,
       0xbfedcba98765432100382,
       0x22fedcb8a9764532100462,
       0xafedcba98765432100468,
       0x9fedcba987654321004a8,
       0x8fedcba98765432100542,
       0x3fedcba98765432100582,
       0xfedcba98765432100642,
       0x22fedc8ba9764532100862,
       0xafedcab98765432100868,
       0x9fedcab987654321008a8,
       0x8fedcab98765432100942,
       0x3fedcab98765432100982,
       0xfedcab98765432100a42,
       0x22fed8cba9764532101062,
       0xafedacb98765432101068,
       0x9fedacb987654321010a8,
       0x8fedacb98765432101142,
       0x3fedacb98765432101182,
       0xfedacb98765432101242,
       0x22fe8dcba9764532102062,
       0xafeadcb98765432102068,
       0x9feadcb987654321020a8,
       0x8feadcb98765432102142,
       0x3feadcb98765432102182,
       0xfeadcb98765432102242,
       0x22f8edcba9764532104062,
       0xafaedcb98765432104068,
       0x9faedcb987654321040a8,
       0x8faedcb98765432104142,
       0x3faedcb98765432104182,
       0xfaedcb98765432104242,
       0x228fedcba9764532108062,
       0xaafedcb98765432108068,
       0x9afedcb987654321080a8,
       0x8afedcb98765432108142,
       0x3afedcb98765432108182,
       0xafedcb98765432108242] (by decide +kernel)
  · exact via ⟨0,5,[3,3,2,2,1,1,2,2,0,2,0,0,0,0,0,0]⟩
      [] (by decide +kernel)
  · exact via ⟨0,6,[4,4,2,2,2,2,2,0,2,2,0,0,0,0,0,0]⟩
      [] (by decide +kernel)
  · exact via ⟨0,6,[4,4,2,2,2,2,2,0,0,2,2,0,0,0,0,0]⟩
      [] (by decide +kernel)
  · exact via ⟨0,5,[1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]⟩
      [0x8fedca98b6745321002a8] (by decide +kernel)
  · exact via ⟨0,5,[1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]⟩
      [0x25fedcb97a862354010262,
       0xffedcb98a764532100268,
       0xefedcb98a6745321002a8,
       0x3fedcba987654321002c2,
       0x2fedcba98765432100342,
       0x5fedcba98547631200382,
       0x25fedcb79a862354010462,
       0xffedcb89a764532100468,
       0xefedcb89a6745321004a8,
       0x3fedcb9a87654321004c2,
       0x2fedcb9a8765432100542,
       0x5fedcb9a8547631200582,
       0x1fedcba98765432100642,
       0xfedcba98765432100a42,
       0xfedcb9a8765432100c42,
       0xfedbca98765432101242,
       0xfedbc9a8765432101442,
       0xfebdca98765432102242,
       0xfebdc9a8765432102442,
       0xfbedca98765432104242,
       0xfbedc9a8765432104442,
       0xbfedca98765432108242,
       0xbfedc9a8765432108442] (by decide +kernel)
  · exact via ⟨0,5,[1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]⟩
      [0x29fedcba987654321000b4,
       0x2afedcba987654321000b8,
       0x29fedcba985476312000e2,
       0x2afedcba985476312000e8,
       0x2afedcba92861073540134,
       0x1dfedcba97862354010162,
       0x1ffedcba98546731200164,
       0x19fedcba92814306750168,
       0x1ffedcba98675432100192,
       0x1dfedcba97238650410194,
       0x19fedcba92438107650198,
       0x22fedcba986745321001a2,
       0x22fedcba984567312001a4,
       0x2bfedcba987654321001a8,
       0x2afedcba921086753401c2,
       0x2cfedcba98765432100234,
       0x23fedcba89765432100252,
       0x23fedcba89547631200254,
       0x1bfedcba43928107650258,
       0x24fedcba89764532100262,
       0x27fedcba89546731200264,
       0x2dfedcba98765432100268,
       0x27fedcba89675432100292,
       0x24fedcba89457631200294,
       0x2dfedcba98547631200298,
       0x2efedcba987654321002a8,
       0x2cfedcba985476312002c2,
       0x2ffedcba98765432100314,
       0x5fedcba98765432100324,
       0x2ffedcba98547631200342,
       0x5fedcba98547631200382,
       0x2cfedcb9a8765432100434,
       0x23fedcb8a9765432100452,
       0x23fedcb8a9547631200454,
       0x1bfedcb4a3928107650458,
       0x24fedcb8a9764532100462,
       0x27fedcb8a9546731200464,
       0x2dfedcb9a8765432100468,
       0x27fedcb8a9675432100492,
       0x24fedcb8a9457631200494,
       0x2dfedcb9a8547631200498,
       0x2efedcb9a87654321004a8,
       0x2cfedcb9a85476312004c2,
       0x2ffedcb9a8765432100514,
       0x5fedcb9a8765432100524,
       0x2ffedcb9a8547631200542,
       0x5fedcb9a8547631200582,
       0xfedcba98765432100614,
       0xfedcba98547631200642,
       0x2cfedc9ba8765432100834,
       0x23fedc8ba9765432100852,
       0x23fedc8ba9547631200854,
       0x1bfedc4ba3928107650858,
       0x24fedc8ba9764532100862,
       0x27fedc8ba9546731200864,
       0x2dfedc9ba8765432100868,
       0x27fedc8ba9675432100892,
       0x24fedc8ba9457631200894,
       0x2dfedc9ba8547631200898,
       0x2efedc9ba87654321008a8,
       0x2cfedc9ba85476312008c2,
       0x2ffedc9ba8765432100914,
       0x5fedc9ba8765432100924,
       0x2ffedc9ba8547631200942,
       0x5fedc9ba8547631200982,
       0xfedcab98765432100a14,
       0xfedcab98547631200a42,
       0xfedca9b8765432100c14,
       0xfedca9b8547631200c42,
       0x2cfed9cba8765432101034,
       0x23fed8cba9765432101052,
       0x23fed8cba9547631201054,
       0x1bfed4cba3928107651058,
       0x24fed8cba9764532101062,
       0x27fed8cba9546731201064,
       0x2dfed9cba8765432101068,
       0x27fed8cba9675432101092,
       0x24fed8cba9457631201094,
       0x2dfed9cba8547631201098,
       0x2efed9cba87654321010a8,
       0x2cfed9cba85476312010c2,
       0x2ffed9cba8765432101114,
       0x5fed9cba8765432101124,
       0x2ffed9cba8547631201142,
       0x5fed9cba8547631201182,
       0xfedacb98765432101214,
       0xfedacb98547631201242,
       0xfedac9b8765432101414,
       0xfedac9b8547631201442,
       0xfeda9cb8765432101814,
       0xfeda9cb8547631201842,
       0x2cfe9dcba8765432102034,
       0x23fe8dcba9765432102052,
       0x23fe8dcba9547631202054,
       0x1bfe4dcba3928107652058,
       0x24fe8dcba9764532102062,
       0x27fe8dcba9546731202064,
       0x2dfe9dcba8765432102068,
       0x27fe8dcba9675432102092,
       0x24fe8dcba9457631202094,
       0x2dfe9dcba8547631202098,
       0x2efe9dcba87654321020a8,
       0x2cfe9dcba85476312020c2,
       0x2ffe9dcba8765432102114,
       0x5fe9dcba8765432102124,
       0x2ffe9dcba8547631202142,
       0x5fe9dcba8547631202182,
       0xfeadcb98765432102214,
       0xfeadcb98547631202242,
       0xfeadc9b8765432102414,
       0xfeadc9b8547631202442,
       0xfead9cb8765432102814,
       0xfead9cb8547631202842,
       0xfea9dcb8765432103014,
       0xfea9dcb8547631203042,
       0x2cf9edcba8765432104034,
       0x23f8edcba9765432104052,
       0x23f8edcba9547631204054,
       0x1bf4edcba3928107654058,
       0x24f8edcba9764532104062,
       0x27f8edcba9546731204064,
       0x2df9edcba8765432104068,
       0x27f8edcba9675432104092,
       0x24f8edcba9457631204094,
       0x2df9edcba8547631204098,
       0x2ef9edcba87654321040a8,
       0x2cf9edcba85476312040c2,
       0x2ff9edcba8765432104114,
       0x5f9edcba8765432104124,
       0x2ff9edcba8547631204142,
       0x5f9edcba8547631204182,
       0xfaedcb98765432104214,
       0xfaedcb98547631204242,
       0xfaedc9b8765432104414,
       0xfaedc9b8547631204442,
       0xfaed9cb8765432104814,
       0xfaed9cb8547631204842,
       0xfae9dcb8765432105014,
       0xfae9dcb8547631205042,
       0xfa9edcb8765432106014,
       0xfa9edcb8547631206042,
       0x2c9fedcba8765432108034,
       0x238fedcba9765432108052,
       0x238fedcba9547631208054,
       0x1b4fedcba3928107658058,
       0x248fedcba9764532108062,
       0x278fedcba9546731208064,
       0x2d9fedcba8765432108068,
       0x278fedcba9675432108092,
       0x248fedcba9457631208094,
       0x2d9fedcba8547631208098,
       0x2e9fedcba87654321080a8,
       0x2c9fedcba85476312080c2,
       0x2f9fedcba8765432108114,
       0x59fedcba8765432108124,
       0x2f9fedcba8547631208142,
       0x59fedcba8547631208182,
       0xafedcb98765432108214,
       0xafedcb98547631208242,
       0xafedc9b8765432108414,
       0xafedc9b8547631208442,
       0xafed9cb8765432108814,
       0xafed9cb8547631208842,
       0xafe9dcb8765432109014,
       0xafe9dcb8547631209042,
       0xaf9edcb876543210a014,
       0xaf9edcb854763120a042,
       0xa9fedcb876543210c014,
       0xa9fedcb854763120c042] (by decide +kernel)
  · exact via ⟨0,6,[4,4,4,2,2,2,2,2,0,0,0,0,0,0,0,0]⟩
      [] (by decide +kernel)
  · exact via ⟨0,5,[3,3,3,1,2,2,2,2,0,0,0,0,0,0,0,0]⟩
      [] (by decide +kernel)
  · exact via ⟨0,6,[4,4,4,2,2,2,2,2,0,0,0,0,0,0,0,0]⟩
      [] (by decide +kernel)
  · exact via ⟨0,5,[3,3,2,2,1,1,2,2,2,0,0,0,0,0,0,0]⟩
      [] (by decide +kernel)
  · exact via ⟨0,6,[4,4,2,2,2,2,2,0,2,2,0,0,0,0,0,0]⟩
      [] (by decide +kernel)
  · exact via ⟨0,6,[4,4,4,2,2,2,2,2,0,0,0,0,0,0,0,0]⟩
      [] (by decide +kernel)

theorem merge0960
    (h0000 : Frontier rows0000)
    (h0896 : Frontier rows0896)
    (h0928 : Frontier rows0928) : Frontier rows0960 := by
  refine extend ?_ links0960
  unfold ext0960
  refine put (fetch h0000 8 rfl) ?_
  refine put (fetch h0000 13 rfl) ?_
  refine put (fetch h0000 14 rfl) ?_
  refine put (fetch h0000 15 rfl) ?_
  refine put (fetch h0896 25 rfl) ?_
  refine put (fetch h0928 1 rfl) ?_
  refine put (fetch h0928 2 rfl) ?_
  refine put (fetch h0928 3 rfl) ?_
  refine put (fetch h0928 5 rfl) ?_
  refine put (fetch h0928 7 rfl) ?_
  refine put (fetch h0928 9 rfl) ?_
  refine put (fetch h0928 10 rfl) ?_
  refine put (fetch h0928 18 rfl) ?_
  refine put (fetch h0928 19 rfl) ?_
  refine put (fetch h0928 20 rfl) ?_
  refine put (fetch h0928 21 rfl) ?_
  refine put (fetch h0928 24 rfl) ?_
  refine put (fetch h0928 25 rfl) ?_
  refine put (fetch h0928 26 rfl) ?_
  refine put (fetch h0928 27 rfl) ?_
  refine put (fetch h0928 28 rfl) ?_
  refine put (fetch h0928 29 rfl) ?_
  refine put (fetch h0928 30 rfl) ?_
  refine put (fetch h0928 31 rfl) ?_
  exact noItems

end Eight.Table
