module

public import Lemma040.EightTable

@[expose] public section

namespace Eight.Table
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 12000000

def ext0672 : List Pos := [⟨5,[32872,32880,35200,36352,61440,6177,6178,8864,10308]⟩,
  ⟨5,[32872,32880,35200,36352,61440,6177,6178,8864]⟩,
  ⟨15,[32976,32992,51456,36352,61440,6209,6210,10372]⟩,
  ⟨15,[32976,32992,51456,36352,61440,6209,16962,10308]⟩,
  ⟨5,[32872,32880,35200,36352,61440,6177,6178,10308,4800]⟩,
  ⟨5,[32872,32880,35200,36352,61440,6177,6178,4800]⟩,
  ⟨15,[32872,32880,35200,36352,61440,6177,4800,6210]⟩,
  ⟨15,[32872,32880,35200,36352,61440,6177,4800,10305]⟩,
  ⟨15,[32872,32880,35200,36352,61440,6177,8864,10306,18466]⟩,
  ⟨5,[32844,32880,35200,36352,61440,6209,6210,8896,10260]⟩,
  ⟨5,[32872,32880,35200,36352,61440,6177,10274,17056]⟩]

theorem links0672 : Linked ext0672 rows0672 := by
  unfold rows0672
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, True.intro⟩
  · exact via ⟨0,6,[4,2,2,1,1,2,1,1,1,1,2,2,2,0,0,0]⟩
      [] (by decide +kernel)
  · exact via ⟨0,6,[4,2,2,1,1,2,1,1,1,1,2,2,2,0,0,0]⟩
      [] (by decide +kernel)
  · exact via ⟨0,4,[2,2,2,1,1,2,0,0,0,0,2,0,0,2,0,0]⟩
      [] (by decide +kernel)
  · exact via ⟨0,4,[2,2,0,0,0,2,0,0,0,0,2,2,2,2,0,0]⟩
      [] (by decide +kernel)
  · exact via ⟨0,4,[0,0,0,2,2,2,2,0,0,0,0,2,2,0,0,2]⟩
      [] (by decide +kernel)
  · exact via ⟨0,6,[2,2,0,1,1,2,4,0,0,0,0,4,2,2,0,2]⟩
      [] (by decide +kernel)
  · exact via ⟨0,4,[0,0,0,2,2,2,2,0,0,0,0,2,0,0,2,2]⟩
      [] (by decide +kernel)
  · exact via ⟨5,5,[6,12,6,0,5,0,6,6,6,6,6,7,0,12,12,0]⟩
      [0xffdceba987654320142a0,
       0xffdceba97865432014320,
       0xffdceb9a87654320144a0,
       0xffdceb9a7865432014520] (by decide +kernel)
  · exact via ⟨0,8,[4,0,0,0,0,4,2,3,1,1,1,6,2,2,2,2]⟩
      [] (by decide +kernel)
  · exact via ⟨1,1,[0,0,0,0,0,6,6,0,0,0,0,6,0,0,0,6]⟩
      [0x10fedcba987654321012c0,
       0x10fedcba97865432101340,
       0x10fedcb9a87654321014c0,
       0x10fedcb9a7865432101540,
       0x4fedcba98765432101818,
       0x3fedcba98765432101842,
       0x3fedcba98765431201844,
       0x10fecdba987564321022a0,
       0x10fecdba97856432102320,
       0x10fecdb9a87564321024a0,
       0x10fecdb9a7856432102520,
       0x4fecdba98756432102818,
       0x3fecdba98756432102822,
       0x3fecdba98756431202824,
       0x2fedcba98765432104818,
       0x1fdecba98765432104822,
       0x1fdecba98765431204824,
       0x1fdceba98756432104842,
       0x1fdceba98756431204844,
       0xfedcba987654321048a0,
       0xfecdba987564321048c0,
       0xfedcba97865432104920,
       0xfecdba97856432104940,
       0xfedcb87a965432104a20,
       0xfecdb87a956432104a40,
       0xfedcb78a965432104c20,
       0xfecdb78a956432104c40] (by decide +kernel)
  · exact via ⟨0,4,[0,0,0,2,2,2,2,0,0,0,0,2,0,2,0,2]⟩
      [] (by decide +kernel)
  · exact via ⟨2,2,[0,2,3,0,5,0,3,3,3,3,3,1,0,3,3,4]⟩
      [0xffedcba987654321012c0,
       0xffedcba97865432101340,
       0xffedcb9a87654321014c0,
       0xffedcb9a7865432101540,
       0xbfedcba987654321022a0,
       0xbfedcba97865432102320,
       0xbfedcb9a87654321024a0,
       0xbfedcb9a7865432102520] (by decide +kernel)
  · exact via ⟨0,6,[1,1,0,0,0,2,2,1,1,1,1,4,2,2,2,2]⟩
      [] (by decide +kernel)
  · exact via ⟨1,1,[0,0,0,0,0,6,0,0,0,0,0,6,6,0,0,6]⟩
      [0x12fedcba987654321012c0,
       0x12fedcba97865432101340,
       0x12fedcb9a87654321014c0,
       0x12fedcb9a7865432101540,
       0xefedcba987654321022a0,
       0xefedcba97865432102320,
       0xefedcb9a87654321024a0,
       0xefedcb9a7865432102520,
       0x2fedcba98765432102818,
       0x1fedcba98765432102844,
       0xfb2d7fa98ec61035428c0,
       0xfb2d7fa9e8c6103542940,
       0xfb2d7f8ea9c6103542a40,
       0xfb2d7fe8a9c6103542c40,
       0xefdecba987654321042a0,
       0xefdecba97865432104320,
       0xefdecb9a87654321044a0,
       0xefdecb9a7865432104520,
       0x2fdecba98765432104818,
       0x1fdecba98765432104844,
       0xfbd27fa98ec61035448c0,
       0xfbd27fa9e8c6103544940,
       0xfbd27f8ea9c6103544a40,
       0xfbd27fe8a9c6103544c40,
       0xfedcba98765432106840] (by decide +kernel)
  · exact via ⟨0,4,[0,0,0,2,2,2,2,0,0,0,0,2,2,0,0,2]⟩
      [] (by decide +kernel)
  · exact via ⟨0,4,[0,0,0,2,2,2,2,0,0,0,0,2,0,2,0,2]⟩
      [] (by decide +kernel)
  · exact via ⟨2,2,[0,3,3,0,5,0,3,3,3,3,3,1,0,3,3,3]⟩
      [] (by decide +kernel)
  · exact via ⟨0,7,[0,0,0,1,1,2,2,2,2,1,1,3,2,2,2,5]⟩
      [] (by decide +kernel)
  · exact via ⟨0,6,[2,0,0,1,1,4,2,0,0,0,0,4,2,2,2,2]⟩
      [] (by decide +kernel)
  · exact via ⟨1,1,[0,0,0,0,0,0,0,0,0,0,0,6,6,6,0,6]⟩
      [] (by decide +kernel)
  · exact via ⟨2,2,[3,3,0,0,0,0,0,3,3,3,3,6,6,3,3,3]⟩
      [0x1afedcba987564320112a0,
       0x1afedcba987654321012c0,
       0x1afedcba97856432011320,
       0x1afedcba97865432101340,
       0x1afedcb9a87564320114a0,
       0x1afedcb9a87654321014c0,
       0x1afedcb9a7856432011520,
       0x1afedcb9a7865432101540,
       0x5fedcba98765432101818,
       0x4fedcba98765432102818,
       0xefedcba98756432012822,
       0x3fedcba98765431202824,
       0xefedcba98765432102841,
       0x3fedcba98756431022844,
       0x2fedcba987654321028a0,
       0x2fedcba987564320128c0,
       0x2fedcba97865432102920,
       0x2fedcba97856432012940,
       0x2fedcb87a965432102a20,
       0x2fedcb87a956432012a40,
       0x2fedcb78a965432102c20,
       0x2fedcb78a956432012c40,
       0x4fdecba98765432104818,
       0xefdecba98756432014822,
       0x3fdecba98765431204824,
       0xefdecba98765432104841,
       0x3fdecba98756431024844,
       0x2fdecba987654321048a0,
       0x2fdecba987564320148c0,
       0x2fdecba97865432104920,
       0x2fdecba97856432014940,
       0x2fdecb87a965432104a20,
       0x2fdecb87a956432014a40,
       0x2fdecb78a965432104c20,
       0x2fdecb78a956432014c40,
       0x1fedcba98765432106820,
       0x1fedcba98756432016840,
       0xfedcb87a96543210281c,
       0xfdecb87a96543210481c] (by decide +kernel)
  · exact via ⟨0,4,[0,0,0,2,2,2,2,0,0,0,0,2,2,0,0,2]⟩
      [] (by decide +kernel)
  · exact via ⟨0,7,[0,0,0,1,1,2,2,2,2,1,1,3,2,2,2,5]⟩
      [] (by decide +kernel)
  · exact via ⟨0,4,[0,0,0,2,2,2,2,0,0,0,0,2,0,0,2,2]⟩
      [] (by decide +kernel)
  · exact via ⟨0,8,[2,2,2,1,1,6,2,0,0,0,0,6,2,2,2,2]⟩
      [] (by decide +kernel)
  · exact via ⟨1,1,[0,0,1,1,1,1,2,1,1,1,1,2,2,1,1,4]⟩
      [0x22fedcba98765432102814,
       0x22fedcba98765423102818,
       0x22fedcba98764532102824,
       0x22fedcba98764523102828] (by decide +kernel)
  · exact via ⟨0,7,[0,0,0,1,1,2,2,2,2,1,1,3,2,2,2,5]⟩
      [] (by decide +kernel)
  · exact via ⟨0,7,[1,2,0,0,0,3,2,1,1,1,1,5,3,2,2,2]⟩
      [] (by decide +kernel)
  · exact via ⟨1,1,[0,0,0,0,0,6,6,0,0,0,0,6,0,0,0,6]⟩
      [0x1f619eb2d0c7f543a812a0,
       0x1f619eb2dc07f543a81320,
       0x1f619ebd20c7f543a814a0,
       0x1f619ebd2c07f543a81520,
       0x6fedcba98765432101818,
       0x16fedcba98756432011842,
       0xbfedcba98765432101844,
       0x5fedcba987654321018c0,
       0x5fedcba97865432101940,
       0x5fedcb87a965432101a40,
       0x5fedcb78a965432101c40,
       0x1f61e9b2d0c7f5438a22a0,
       0x1f61e9b2dc07f5438a2320,
       0x1f61e9bd20c7f5438a24a0,
       0x1f61e9bd2c07f5438a2520,
       0x6fecdba98765432012818,
       0x16fecdba98756432102841,
       0xbfecdba98765432012844,
       0x5fecdba987654320128c0,
       0x5fecdba97865432012940,
       0x5fecdb87a965432012a40,
       0x5fecdb78a965432012c40,
       0x26fedcba987654321042a0,
       0x26fedcba97865432104320,
       0x26fedcb9a87654321044a0,
       0x26fedcb9a7865432104520,
       0x4fedcba98765432104818,
       0x3fedcba98765432104824,
       0x14fedcba98765432104841,
       0x14fecdba98765432014842,
       0x26d97f5432cb10ea84844,
       0x1fedcba987654321048c0,
       0x1fedcba97865432104940,
       0x1fedcb87a965432104a40,
       0x1fedcb78a965432104c40,
       0xfedcba98765432105840,
       0xfecdba98765432016840] (by decide +kernel)
  · exact via ⟨0,4,[0,0,0,2,2,2,2,0,0,0,0,2,2,0,0,2]⟩
      [] (by decide +kernel)
  · exact via ⟨0,4,[0,0,0,2,2,2,2,0,0,0,0,2,0,0,2,2]⟩
      [] (by decide +kernel)
  · exact via ⟨0,7,[0,0,0,1,1,2,2,2,2,1,1,3,2,2,2,5]⟩
      [] (by decide +kernel)

theorem merge0672
    (h0160 : Frontier rows0160)
    (h0192 : Frontier rows0192)
    (h0480 : Frontier rows0480)
    (h0512 : Frontier rows0512)
    (h0608 : Frontier rows0608)
    (h0640 : Frontier rows0640) : Frontier rows0672 := by
  refine extend ?_ links0672
  unfold ext0672
  refine put (fetch h0160 30 rfl) ?_
  refine put (fetch h0192 16 rfl) ?_
  refine put (fetch h0480 28 rfl) ?_
  refine put (fetch h0512 21 rfl) ?_
  refine put (fetch h0608 18 rfl) ?_
  refine put (fetch h0608 22 rfl) ?_
  refine put (fetch h0608 23 rfl) ?_
  refine put (fetch h0608 25 rfl) ?_
  refine put (fetch h0608 29 rfl) ?_
  refine put (fetch h0608 30 rfl) ?_
  refine put (fetch h0640 17 rfl) ?_
  exact noItems

end Eight.Table
