module

public import Lemma040.EightTable

@[expose] public section

namespace Eight.Table
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 12000000

def ext1312 : List Pos := [⟨15,[33064,34864,33216,36352,61440,4880,6216,4704]⟩,
  ⟨15,[33064,34864,33216,36352,61440,4880,6216,4768]⟩,
  ⟨15,[33064,34864,33216,36352,61440,4704,5392,6280,6401]⟩,
  ⟨15,[33064,34864,33216,36352,61440,4704,5392,6280,9376]⟩,
  ⟨15,[33064,34864,33216,36352,61440,4704,5392,6280,10560]⟩]

theorem links1312 : Linked ext1312 rows1312 := by
  unfold rows1312
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, True.intro⟩
  · exact via ⟨1,1,[1,1,1,0,1,0,1,1,0,1,1,1,3,3,3,0]⟩
      [0x2fedcba98765432101901,
       0x2fedcba98765432011902,
       0x2fedcba98765430211904,
       0x3fedcba987654321024a0,
       0x4fedcba98765432102940,
       0x4fedc876ba95342102b00,
       0x3fdecba987654321044a0,
       0x4fdecba98765432104940,
       0x4fdec876ba95342104b00] (by decide +kernel)
  · exact via ⟨0,6,[0,0,0,0,4,2,0,0,4,2,2,2,4,0,0,2]⟩
      [] (by decide +kernel)
  · exact via ⟨0,5,[2,0,0,1,1,1,1,1,3,1,0,2,3,0,0,2]⟩
      [] (by decide +kernel)
  · exact via ⟨0,5,[0,0,0,1,1,2,1,1,2,1,1,2,1,1,1,3]⟩
      [] (by decide +kernel)
  · exact via ⟨0,5,[2,0,0,1,1,1,1,1,3,1,0,2,1,2,0,2]⟩
      [] (by decide +kernel)
  · exact via ⟨0,5,[0,0,0,1,1,1,3,1,3,1,0,2,1,2,0,2]⟩
      [] (by decide +kernel)
  · exact via ⟨0,5,[0,0,0,1,1,1,1,3,3,1,0,2,1,2,0,2]⟩
      [] (by decide +kernel)
  · exact via ⟨0,4,[0,0,0,1,1,1,1,1,2,1,0,1,1,1,1,2]⟩
      [] (by decide +kernel)
  · exact via ⟨1,1,[0,0,0,0,2,0,2,2,0,2,2,4,2,0,2,2]⟩
      [] (by decide +kernel)
  · exact via ⟨1,1,[0,0,0,0,3,0,3,0,0,3,0,6,6,0,0,0]⟩
      [0x9fedcba98765432101260,
       0xafedcba987654321012a0,
       0xafedc876ba95342101460,
       0x8fedcb9a86754321014a0,
       0x7fedcba98765432101510,
       0x7fedc876ba95342101888,
       0x6fedcba98765432101901,
       0x6fedcba98765432011902,
       0x6fedcba98765430211904,
       0x5fedcba98765432102260,
       0x4fedcba98765432102901,
       0x4fedcba98765432012902,
       0x4fedcba98765430212904,
       0x3fedcba98765432102940,
       0x2fedcba98765432102980,
       0x3fedc876ba95342102b00,
       0x2fedc876ba95342102d00,
       0x5fdecba98765432104260,
       0x4fdecba98765432104901,
       0x4fdecba98765432014902,
       0x4fdecba98765430214904,
       0x3fdecba98765432104940,
       0x2fdecba98765432104980,
       0x3fdec876ba95342104b00,
       0x2fdec876ba95342104d00,
       0x1fedcba98765432106900,
       0xfdecba98765432102498,
       0xfedcba98765432104498] (by decide +kernel)
  · exact via ⟨0,6,[4,4,2,2,2,2,2,0,2,0,2,0,0,0,0,0]⟩
      [] (by decide +kernel)
  · exact via ⟨0,7,[0,0,0,2,1,5,2,2,2,4,0,1,4,0,0,3]⟩
      [] (by decide +kernel)
  · exact via ⟨0,4,[0,0,0,1,1,2,1,1,1,1,1,1,2,0,0,2]⟩
      [] (by decide +kernel)
  · exact via ⟨0,7,[2,0,0,2,2,2,1,1,5,0,2,2,4,0,0,3]⟩
      [] (by decide +kernel)
  · exact via ⟨0,7,[0,0,0,2,2,2,1,3,5,0,2,2,4,0,0,3]⟩
      [] (by decide +kernel)
  · exact via ⟨0,6,[0,0,0,0,4,2,0,0,4,2,2,2,2,2,0,2]⟩
      [] (by decide +kernel)
  · exact via ⟨0,5,[0,0,0,1,1,3,3,0,1,1,2,1,1,2,0,2]⟩
      [] (by decide +kernel)
  · exact via ⟨0,4,[0,0,0,1,1,2,1,1,1,1,1,1,1,1,0,2]⟩
      [] (by decide +kernel)
  · exact via ⟨0,7,[0,0,0,2,2,2,3,1,5,0,2,2,2,2,0,3]⟩
      [] (by decide +kernel)
  · exact via ⟨0,4,[0,0,0,1,1,1,1,1,2,1,1,1,1,1,0,2]⟩
      [] (by decide +kernel)
  · exact via ⟨0,7,[0,0,0,2,2,2,1,1,5,0,2,2,4,2,0,3]⟩
      [] (by decide +kernel)
  · exact via ⟨1,1,[0,0,0,0,0,0,2,2,2,2,2,0,4,2,2,2]⟩
      [0x9fedcba987654321012a0,
       0x8fedcba987654321014a0,
       0x16fedc867ba95342101848,
       0x14fedcba98765432101888,
       0x7fedcba98765432101901,
       0x7fedcba98765432011902,
       0x7fedcba98765430211904,
       0x6fedcba98765432101980,
       0x5fedcba98765432102310,
       0x4fedcba98765432102460,
       0x3fedcba987654321024a0,
       0x2fedcba98765432102940,
       0x1fedcba98765432102b00,
       0xfedcba98765432103900,
       0x5fdecba98765432104310,
       0x4fdecba98765432104460,
       0x3fdecba987654321044a0,
       0x2fdecba98765432104940,
       0x1fdecba98765432104b00,
       0xfdecba98765432105900] (by decide +kernel)
  · exact via ⟨0,6,[4,2,3,1,2,1,2,2,1,1,1,1,1,0,0,0]⟩
      [] (by decide +kernel)
  · exact via ⟨0,7,[5,3,4,2,2,1,2,2,1,1,1,1,1,0,0,0]⟩
      [] (by decide +kernel)
  · exact via ⟨0,5,[3,2,2,1,2,1,1,1,1,1,1,1,1,0,0,0]⟩
      [] (by decide +kernel)
  · exact via ⟨0,6,[4,3,3,2,2,1,1,1,1,1,1,1,1,0,0,0]⟩
      [] (by decide +kernel)
  · exact via ⟨0,5,[3,2,2,1,2,1,1,1,1,1,1,1,1,0,0,0]⟩
      [] (by decide +kernel)
  · exact via ⟨0,6,[4,2,3,1,2,1,2,2,1,1,1,1,1,0,0,0]⟩
      [] (by decide +kernel)
  · exact via ⟨0,6,[4,2,2,1,2,1,1,1,1,1,2,2,2,0,0,0]⟩
      [] (by decide +kernel)
  · exact via ⟨0,5,[3,2,2,1,2,1,1,1,1,1,1,1,1,0,0,0]⟩
      [] (by decide +kernel)
  · exact via ⟨0,6,[4,2,4,2,2,0,2,2,0,0,2,0,0,2,0,0]⟩
      [] (by decide +kernel)
  · exact via ⟨0,5,[1,0,0,2,1,2,1,1,3,1,0,1,1,1,0,3]⟩
      [] (by decide +kernel)

theorem merge1312
    (h1280 : Frontier rows1280) : Frontier rows1312 := by
  refine extend ?_ links1312
  unfold ext1312
  refine put (fetch h1280 27 rfl) ?_
  refine put (fetch h1280 28 rfl) ?_
  refine put (fetch h1280 29 rfl) ?_
  refine put (fetch h1280 30 rfl) ?_
  refine put (fetch h1280 31 rfl) ?_
  exact noItems

end Eight.Table
