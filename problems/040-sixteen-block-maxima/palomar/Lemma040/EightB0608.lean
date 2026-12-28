module

public import Lemma040.EightTable

@[expose] public section

namespace Eight.Table
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 12000000

def ext0608 : List Pos := [⟨15,[32976,32992,36096,36352,61440,5185,9282,6274,17540]⟩,
  ⟨15,[32976,32992,36096,36352,61440,5185,10306,9348,18561,6280]⟩,
  ⟨15,[32976,32992,36096,36352,61440,5185,5186,6276,4992]⟩,
  ⟨15,[32976,32992,36096,36352,61440,5185,5186,10308,6280,6192]⟩,
  ⟨15,[32872,32880,35200,36352,61440,6177,6178,8864,10308,4800]⟩,
  ⟨15,[32872,32880,35200,36352,61440,6177,6178,8864,4800]⟩,
  ⟨5,[32872,32880,35200,36352,61440,6177,6178,10308,4800,5440]⟩,
  ⟨5,[32872,32880,35200,36352,61440,6177,6178,4800,5440]⟩,
  ⟨15,[32872,32880,35200,36352,61440,4768,5440,8896]⟩,
  ⟨15,[32872,32880,35200,36352,61440,4768,8896,4928]⟩]

theorem links0608 : Linked ext0608 rows0608 := by
  unfold rows0608
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, True.intro⟩
  · exact via ⟨0,6,[2,0,0,1,1,2,4,2,0,2,0,2,2,2,0,2]⟩
      [] (by decide +kernel)
  · exact via ⟨0,5,[0,0,0,1,1,2,3,2,1,2,0,1,1,2,0,2]⟩
      [] (by decide +kernel)
  · exact via ⟨0,6,[0,0,0,1,1,4,2,2,0,2,0,2,4,2,0,2]⟩
      [] (by decide +kernel)
  · exact via ⟨0,5,[0,0,0,0,0,2,1,2,1,3,2,2,1,1,1,2]⟩
      [] (by decide +kernel)
  · exact via ⟨0,8,[0,0,0,0,0,4,2,6,2,4,0,4,2,2,2,2]⟩
      [] (by decide +kernel)
  · exact via ⟨0,5,[0,0,0,1,1,2,3,1,0,1,0,2,2,1,2,2]⟩
      [] (by decide +kernel)
  · exact via ⟨2,2,[0,0,0,0,0,0,0,6,6,3,3,6,3,3,3,6]⟩
      [] (by decide +kernel)
  · exact via ⟨2,2,[0,0,0,0,0,3,3,6,3,6,3,6,3,3,0,6]⟩
      [0x10fedcba98765432101340,
       0x10fedcb87a9654321014c0,
       0xffedcba98765432101540,
       0x6fedcba98765432101841,
       0x6fedcba98765432011842,
       0x6fedcba98765430211844,
       0x5fedcba98765432101940,
       0x5fedcb87a965432101c40,
       0x10fecdba98756432102320,
       0x10fecdb87a9564321024a0,
       0xffecdba98756432102520,
       0x6fecdba98756432102821,
       0x6fecdba98756432012822,
       0x6fecdba98756430212824,
       0x5fecdba98756432102920,
       0x5fecdb87a956432102c20,
       0x4fedcba98765432103820,
       0x4fecdba98756432103840,
       0x3fedcba98765432104320,
       0x3fecdba98756432104340,
       0x3fedcb87a9654321044a0,
       0x3fecdb87a9564321044c0,
       0x2fedcba987654321048a0,
       0x2fecdba987564321048c0,
       0x2fedcb87a965432104a20,
       0x2fecdb87a956432104a40,
       0x1fedcba98765432105840,
       0x1fecdba98756432106820,
       0xfedcb87a965432104318,
       0xfedcba98765432104498] (by decide +kernel)
  · exact via ⟨0,6,[4,2,2,1,1,3,1,1,2,2,1,1,1,0,0,0]⟩
      [] (by decide +kernel)
  · exact via ⟨0,6,[4,2,2,1,1,3,1,1,2,2,1,1,1,0,0,0]⟩
      [] (by decide +kernel)
  · exact via ⟨0,5,[3,2,2,1,1,2,1,1,1,1,1,1,1,0,0,0]⟩
      [] (by decide +kernel)
  · exact via ⟨0,6,[4,2,2,1,1,2,1,1,1,1,2,2,2,0,0,0]⟩
      [] (by decide +kernel)
  · exact via ⟨0,6,[4,2,2,1,1,2,1,1,1,1,2,2,2,0,0,0]⟩
      [] (by decide +kernel)
  · exact via ⟨0,5,[3,2,2,1,1,2,1,1,1,1,1,1,1,0,0,0]⟩
      [] (by decide +kernel)
  · exact via ⟨0,6,[4,2,0,0,0,4,2,2,2,2,2,0,0,2,0,0]⟩
      [] (by decide +kernel)
  · exact via ⟨0,6,[0,0,0,0,0,2,2,2,2,4,2,2,4,0,0,2]⟩
      [] (by decide +kernel)
  · exact via ⟨0,4,[0,0,0,0,0,0,2,2,2,2,0,2,2,0,0,2]⟩
      [] (by decide +kernel)
  · exact via ⟨0,4,[0,0,0,2,2,2,2,0,0,0,0,2,2,0,0,2]⟩
      [] (by decide +kernel)
  · exact via ⟨1,1,[0,1,1,0,2,0,1,2,2,2,2,1,0,1,1,2]⟩
      [0x15cedfb37546a102981340,
       0x15cedfb54376a1029814c0,
       0x18fedcba98765432101540,
       0x16fedcba987654321022a0,
       0x13b1d673ce0af982542320,
       0x13b1d67e03caf9825424a0] (by decide +kernel)
  · exact via ⟨0,7,[1,1,0,0,0,2,2,3,1,2,2,5,2,2,0,3]⟩
      [] (by decide +kernel)
  · exact via ⟨0,6,[0,0,0,1,1,2,4,2,2,2,0,2,2,2,0,2]⟩
      [] (by decide +kernel)
  · exact via ⟨0,6,[0,0,0,1,1,2,4,2,0,2,0,2,2,2,2,2]⟩
      [] (by decide +kernel)
  · exact via ⟨1,1,[0,0,1,0,2,0,2,2,2,2,2,1,0,1,1,3]⟩
      [0x18cedf72b98a6103541340,
       0x18cedf7982ba61035414c0,
       0x1dfedcba98765432101540,
       0x1bfedcba987654321022a0,
       0x16a2e760cd1bf983542320,
       0x16a2e76d10cbf9835424a0,
       0x3fedcba98765432102844,
       0x2fedcba987654321028c0,
       0x1fedcba98765432102940,
       0x2fedcb87a965432102a40,
       0x1fedcb87a965432102c40,
       0x1bfdecba987654321042a0,
       0x16ae2760cd1bf983544320,
       0x16ae276d10cbf9835444a0,
       0x3fdecba98765432104844,
       0x2fdecba987654321048c0,
       0x1fdecba98765432104940,
       0x2fdecb87a965432104a40,
       0x1fdecb87a965432104c40,
       0xfedcba98765432106840] (by decide +kernel)
  · exact via ⟨0,7,[1,2,0,0,0,1,2,2,2,2,2,5,3,0,0,4]⟩
      [] (by decide +kernel)
  · exact via ⟨0,6,[0,0,0,1,1,2,2,1,1,2,2,3,1,1,1,4]⟩
      [] (by decide +kernel)
  · exact via ⟨0,6,[2,0,0,1,1,2,4,2,0,2,0,2,2,2,0,2]⟩
      [] (by decide +kernel)
  · exact via ⟨0,6,[2,0,0,1,1,4,2,2,0,2,0,2,2,2,0,2]⟩
      [] (by decide +kernel)
  · exact via ⟨0,5,[1,1,0,0,0,1,1,1,1,2,2,3,1,1,0,3]⟩
      [] (by decide +kernel)
  · exact via ⟨0,4,[0,0,0,2,2,2,2,0,0,0,0,2,0,2,0,2]⟩
      [] (by decide +kernel)
  · exact via ⟨0,6,[1,1,0,1,1,4,2,2,0,2,0,2,1,2,1,2]⟩
      [] (by decide +kernel)
  · exact via ⟨2,2,[0,1,3,3,3,3,0,3,3,3,3,0,0,3,3,5]⟩
      [] (by decide +kernel)
  · exact via ⟨0,6,[1,2,0,0,0,1,3,2,1,1,1,4,1,2,1,2]⟩
      [] (by decide +kernel)

theorem merge0608
    (h0096 : Frontier rows0096)
    (h0128 : Frontier rows0128)
    (h0160 : Frontier rows0160)
    (h0192 : Frontier rows0192)
    (h0544 : Frontier rows0544)
    (h0576 : Frontier rows0576) : Frontier rows0608 := by
  refine extend ?_ links0608
  unfold ext0608
  refine put (fetch h0096 20 rfl) ?_
  refine put (fetch h0096 30 rfl) ?_
  refine put (fetch h0128 16 rfl) ?_
  refine put (fetch h0128 20 rfl) ?_
  refine put (fetch h0160 29 rfl) ?_
  refine put (fetch h0192 12 rfl) ?_
  refine put (fetch h0544 25 rfl) ?_
  refine put (fetch h0544 28 rfl) ?_
  refine put (fetch h0576 22 rfl) ?_
  refine put (fetch h0576 31 rfl) ?_
  exact noItems

end Eight.Table
