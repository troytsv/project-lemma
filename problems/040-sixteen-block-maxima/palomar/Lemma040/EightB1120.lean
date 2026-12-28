module

public import Lemma040.EightTable

@[expose] public section

namespace Eight.Table
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 12000000

def ext1120 : List Pos := [⟨14,[15,51,197,785,1108,344]⟩,
  ⟨14,[15,51,197,785,1108,360]⟩,
  ⟨14,[15,51,197,785,1108,408]⟩,
  ⟨14,[15,51,197,785,1108,804]⟩,
  ⟨14,[15,51,197,785,1108,834]⟩,
  ⟨14,[15,51,197,785,1108,1176]⟩,
  ⟨14,[15,51,197,785,1108,1316]⟩,
  ⟨14,[15,51,197,785,1108,1346]⟩,
  ⟨4,[15,51,197,785,1108,1410]⟩,
  ⟨14,[15,51,197,785,1108,2136]⟩,
  ⟨14,[15,51,197,785,1108,2200]⟩,
  ⟨4,[15,51,197,785,1108,2324]⟩,
  ⟨14,[15,51,197,785,1108,2340]⟩,
  ⟨14,[15,51,197,785,1108,2370,6164]⟩,
  ⟨4,[15,51,197,785,1108,2370]⟩]

theorem links1120 : Linked ext1120 rows1120 := by
  unfold rows1120
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, True.intro⟩
  · exact via ⟨0,5,[1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]⟩
      [0xdfedcba98765432100942,
       0xdfedcba89765432100a42,
       0xdfedbca98765432101142,
       0xdfedbca89765432101242] (by decide +kernel)
  · exact via ⟨0,5,[1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]⟩
      [0x1fedcba98765432100158,
       0x2fedcba98765432100168,
       0x3fedcba98765432100198,
       0x1fedcba89765432100258,
       0x2fedcba89765432100268,
       0x3fedcba89765432100298,
       0x4fedcba98765432100324,
       0x5fedcba98765432100342,
       0x6fedcba98765432100498,
       0x7fedcba98765432100524,
       0x8fedcba98765432100542,
       0x9fedcba98765432100582,
       0x7fedcba89765432100624,
       0x8fedcba89765432100642,
       0x9fedcba89765432100682,
       0xafedcba98765432100858,
       0xbfedcba98765432100898,
       0xcfedcba98765432100914,
       0xdfedcba98765432100924,
       0xffedcba98765432100942,
       0xcfedcba89765432100a14,
       0xdfedcba89765432100a24,
       0xffedcba89765432100a42,
       0xafedbca98765432101058,
       0xbfedbca98765432101098,
       0xcfedbca98765432101114,
       0xdfedbca98765432101124,
       0xffedbca98765432101142,
       0xcfedbca89765432101214,
       0xdfedbca89765432101224,
       0xffedbca89765432101242,
       0xfedcba98765432101814,
       0xafebdca98765432102058,
       0xbfebdca98765432102098,
       0xcfebdca98765432102114,
       0xdfebdca98765432102124,
       0xffebdca98765432102142,
       0xcfebdca89765432102214,
       0xdfebdca89765432102224,
       0xffebdca89765432102242,
       0xfecdba98765432102814,
       0xfecbda98765432103014,
       0xafbedca98765432104058,
       0xbfbedca98765432104098,
       0xcfbedca98765432104114,
       0xdfbedca98765432104124,
       0xffbedca98765432104142,
       0xcfbedca89765432104214,
       0xdfbedca89765432104224,
       0xffbedca89765432104242,
       0xfcedba98765432104814,
       0xfcebda98765432105014,
       0xfcbeda98765432106014,
       0xabfedca98765432108058,
       0xbbfedca98765432108098,
       0xcbfedca98765432108114,
       0xdbfedca98765432108124,
       0xfbfedca98765432108142,
       0xcbfedca89765432108214,
       0xdbfedca89765432108224,
       0xfbfedca89765432108242,
       0xcfedba98765432108814,
       0xcfebda98765432109014,
       0xcfbeda9876543210a014,
       0xcbfeda9876543210c014] (by decide +kernel)
  · exact via ⟨0,7,[5,3,3,1,4,2,2,2,2,2,0,0,0,0,0,0]⟩
      [] (by decide +kernel)
  · exact via ⟨0,8,[6,4,4,2,4,2,2,2,2,2,0,0,0,0,0,0]⟩
      [] (by decide +kernel)
  · exact via ⟨0,6,[4,2,3,1,3,1,2,2,2,2,0,0,0,0,0,0]⟩
      [] (by decide +kernel)
  · exact via ⟨0,8,[6,4,4,2,4,2,2,2,2,2,0,0,0,0,0,0]⟩
      [] (by decide +kernel)
  · exact via ⟨0,6,[4,2,3,1,3,1,2,2,2,2,0,0,0,0,0,0]⟩
      [] (by decide +kernel)
  · exact via ⟨0,6,[4,2,3,1,3,1,2,2,2,2,0,0,0,0,0,0]⟩
      [] (by decide +kernel)
  · exact via ⟨0,8,[6,4,4,2,4,2,2,2,2,2,0,0,0,0,0,0]⟩
      [] (by decide +kernel)
  · exact via ⟨0,8,[6,4,4,2,4,2,2,2,2,2,0,0,0,0,0,0]⟩
      [] (by decide +kernel)
  · exact via ⟨0,6,[4,2,3,1,3,1,2,2,2,2,0,0,0,0,0,0]⟩
      [] (by decide +kernel)
  · exact via ⟨0,6,[4,2,3,1,3,1,2,2,2,2,0,0,0,0,0,0]⟩
      [] (by decide +kernel)
  · exact via ⟨0,8,[6,4,4,2,4,2,2,2,2,2,0,0,0,0,0,0]⟩
      [] (by decide +kernel)
  · exact via ⟨0,4,[2,2,1,1,1,1,2,0,2,0,2,0,0,0,0,0]⟩
      [] (by decide +kernel)
  · exact via ⟨0,6,[4,4,2,2,2,2,0,2,2,0,2,0,0,0,0,0]⟩
      [] (by decide +kernel)
  · exact via ⟨0,3,[1,0,0,0,0,0,1,1,1,1,1,1,1,0,1,1]⟩
      [] (by decide +kernel)
  · exact via ⟨0,6,[2,0,0,0,0,0,4,2,2,0,4,2,2,0,2,2]⟩
      [] (by decide +kernel)
  · exact via ⟨0,6,[2,0,0,0,0,0,0,4,2,0,2,4,2,2,2,2]⟩
      [] (by decide +kernel)
  · exact via ⟨0,4,[1,1,0,0,0,0,1,1,2,1,1,1,1,1,1,2]⟩
      [] (by decide +kernel)
  · exact via ⟨0,4,[1,0,0,0,0,0,1,1,2,2,1,1,1,1,1,2]⟩
      [] (by decide +kernel)
  · exact via ⟨0,5,[3,2,0,0,0,0,1,1,1,1,1,3,0,1,2,2]⟩
      [] (by decide +kernel)
  · exact via ⟨0,5,[1,2,0,0,0,0,1,1,1,3,1,3,0,1,2,2]⟩
      [] (by decide +kernel)
  · exact via ⟨1,1,[3,0,0,0,0,0,0,0,0,3,3,0,3,3,3,3]⟩
      [0x6fedcba987654321012c0,
       0x5fedcba987654321014c0,
       0x4fedcba98765432101c80,
       0x5fba9edc86754321022c0,
       0x3fedcba98765432102502,
       0x3fedcba98765431202504,
       0x3fedcba98765413202508,
       0x3fedcba98765143202510,
       0x3fedcba98761543202520,
       0x2fedcba98765432102700,
       0x2fba9edc8675432103500,
       0x1fedcba98765432104803,
       0x1fedcba98765431204805,
       0x1fedcba98765413204809,
       0x1fedcba98765143204811,
       0x1fedcba98761543204821,
       0xfedcba98765432104a02,
       0xfedcba98765431204a04,
       0xfedcba98765413204a08,
       0xfedcba98765143204a10,
       0xfedcba98761543204a20,
       0xfba9edc8675432105802,
       0xfba9edc8675431205804,
       0xfba9edc8675413205808,
       0xfba9edc8675143205810,
       0xfba9edc8671543205820,
       0x4fba9edc8675432106240] (by decide +kernel)
  · exact via ⟨0,5,[2,1,3,1,2,1,3,1,1,0,1,2,0,0,0,0]⟩
      [] (by decide +kernel)
  · exact via ⟨0,5,[2,1,3,1,2,1,1,3,1,0,1,2,0,0,0,0]⟩
      [] (by decide +kernel)
  · exact via ⟨0,6,[1,2,1,0,0,0,2,0,2,4,2,2,2,0,2,2]⟩
      [] (by decide +kernel)
  · exact via ⟨0,3,[0,1,0,0,0,0,1,1,1,1,1,1,1,0,1,1]⟩
      [] (by decide +kernel)
  · exact via ⟨0,4,[1,1,0,0,0,0,1,1,2,1,1,1,2,0,1,2]⟩
      [] (by decide +kernel)
  · exact via ⟨0,6,[0,2,0,0,0,0,0,4,2,2,0,4,2,2,2,2]⟩
      [] (by decide +kernel)
  · exact via ⟨0,4,[1,1,0,0,0,0,1,0,1,2,2,2,1,0,1,2]⟩
      [] (by decide +kernel)
  · exact via ⟨0,4,[1,1,1,0,0,0,1,1,1,1,1,2,1,0,1,2]⟩
      [] (by decide +kernel)
  · exact via ⟨0,7,[2,2,1,0,0,0,2,0,2,5,2,3,2,0,3,2]⟩
      [] (by decide +kernel)

theorem merge1120
    (h1056 : Frontier rows1056)
    (h1088 : Frontier rows1088) : Frontier rows1120 := by
  refine extend ?_ links1120
  unfold ext1120
  refine put (fetch h1056 18 rfl) ?_
  refine put (fetch h1056 19 rfl) ?_
  refine put (fetch h1056 20 rfl) ?_
  refine put (fetch h1056 21 rfl) ?_
  refine put (fetch h1056 22 rfl) ?_
  refine put (fetch h1056 23 rfl) ?_
  refine put (fetch h1056 24 rfl) ?_
  refine put (fetch h1056 25 rfl) ?_
  refine put (fetch h1088 9 rfl) ?_
  refine put (fetch h1088 10 rfl) ?_
  refine put (fetch h1088 11 rfl) ?_
  refine put (fetch h1088 14 rfl) ?_
  refine put (fetch h1088 15 rfl) ?_
  refine put (fetch h1088 30 rfl) ?_
  refine put (fetch h1088 31 rfl) ?_
  exact noItems

end Eight.Table
