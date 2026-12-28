module

public import Lemma040.EightTable

@[expose] public section

namespace Eight.Table
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 12000000

def ext0576 : List Pos := [⟨15,[32872,32880,35200,36352,61440,4768,5408,4928]⟩,
  ⟨15,[32872,32880,35200,36352,61440,4768,5408,6168]⟩,
  ⟨15,[32872,32880,35200,36352,61440,4768,5408,6177]⟩,
  ⟨15,[32872,32880,35200,36352,61440,6177,4800,5440,6168]⟩,
  ⟨5,[32872,32880,35200,36352,61440,6177,6178,10308,4800,5440]⟩,
  ⟨5,[32872,32880,35200,36352,61440,6177,6178,4800,5440]⟩,
  ⟨15,[32872,32880,35200,36352,61440,6177,4800,5440,8992]⟩,
  ⟨15,[32872,32880,35200,36352,61440,6177,4800,5440,10305]⟩,
  ⟨15,[32872,32880,35200,36352,61440,6177,8864,9504,10306,4928]⟩]

theorem links0576 : Linked ext0576 rows0576 := by
  unfold rows0576
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, True.intro⟩
  · exact via ⟨0,4,[0,0,0,2,2,2,2,0,0,0,0,2,0,2,0,2]⟩
      [] (by decide +kernel)
  · exact via ⟨5,5,[7,7,5,0,3,0,0,7,7,9,9,11,9,11,7,0]⟩
      [0x9fedcba98765432101340,
       0x9fedcb9a78654321014c0,
       0xfedcba98765432102818,
       0x5fecdba98756431022844] (by decide +kernel)
  · exact via ⟨0,6,[0,0,0,1,1,2,4,3,1,1,1,2,2,2,0,2]⟩
      [] (by decide +kernel)
  · exact via ⟨0,5,[0,0,0,1,1,2,3,1,1,1,1,1,2,1,1,2]⟩
      [] (by decide +kernel)
  · exact via ⟨5,5,[7,7,7,0,5,0,0,7,7,9,9,9,9,7,7,0]⟩
      [0x7fedcba98765432101818,
       0x9fedcba98765432101822,
       0x9fedcba98765431201824,
       0xafedcba98765432102320,
       0xafedcb9a78654321024a0,
       0xbfedcba98765432102841,
       0x2fecdba98756432012842,
       0x2fecdba98756430212844,
       0x1fedcba987654321028c0,
       0x1fedcb9a7865432102940,
       0x1fedcb87a965432102a40,
       0x1fedcb789a65432102c40,
       0xafdecba98765432104320,
       0xafdecb9a78654321044a0,
       0xbfdecba98765432104841,
       0x2fcedba98756432014842,
       0x2fcedba98756430214844,
       0x1fdecba987654321048c0,
       0x1fdecb9a7865432104940,
       0x1fdecb87a965432104a40,
       0x1fdecb789a65432104c40,
       0xfedcba98765432106840] (by decide +kernel)
  · exact via ⟨0,6,[0,0,0,0,0,2,2,3,1,1,1,2,4,2,2,2]⟩
      [] (by decide +kernel)
  · exact via ⟨0,4,[0,0,0,0,0,3,0,1,2,2,1,1,1,2,0,1]⟩
      [] (by decide +kernel)
  · exact via ⟨0,4,[0,0,0,0,0,1,2,1,2,2,1,1,1,2,0,1]⟩
      [] (by decide +kernel)
  · exact via ⟨0,5,[1,0,0,1,1,3,2,1,1,1,1,1,1,2,0,2]⟩
      [] (by decide +kernel)
  · exact via ⟨0,4,[0,0,0,2,2,2,2,0,0,0,0,2,0,2,0,2]⟩
      [] (by decide +kernel)
  · exact via ⟨0,6,[2,0,0,1,1,4,2,1,1,1,1,2,2,2,0,2]⟩
      [] (by decide +kernel)
  · exact via ⟨0,6,[2,0,0,1,1,4,2,1,1,1,1,2,2,2,0,2]⟩
      [] (by decide +kernel)
  · exact via ⟨5,5,[7,5,7,0,7,2,0,7,7,7,7,9,9,9,7,2]⟩
      [] (by decide +kernel)
  · exact via ⟨6,6,[8,7,7,0,8,1,0,10,8,10,10,10,11,10,8,1]⟩
      [0xfedcb789a6543120281a,
       0xfedcb789a6543210281c] (by decide +kernel)
  · exact via ⟨4,4,[6,5,5,0,4,1,0,6,6,6,6,7,7,7,6,1]⟩
      [0x5fedcba98765432101340,
       0x5fedcb9a78654321014c0,
       0x4fedcba98765432102818,
       0x15fecdba98756432102841,
       0xcfedcba98765432102842,
       0xcfedcba98765431202844,
       0x3fedcba987654321028c0,
       0x3fedcb9a7865432102940,
       0x3fedcb87a965432102a40,
       0x3fedcb789a65432102c40,
       0x2fedcba98765432103840,
       0x1560bdca8975f4321e6840,
       0xfedcb87a965432101318,
       0xfedcb789a65432101498,
       0x1fedcb789a6543120281a,
       0x1fedcb789a6543210281c] (by decide +kernel)
  · exact via ⟨0,6,[0,0,0,1,1,4,2,3,1,1,1,2,2,2,0,2]⟩
      [] (by decide +kernel)
  · exact via ⟨0,6,[0,0,0,0,0,2,2,1,1,1,1,2,4,4,2,2]⟩
      [] (by decide +kernel)
  · exact via ⟨0,5,[0,0,0,1,1,3,2,1,1,1,1,1,2,1,1,2]⟩
      [] (by decide +kernel)
  · exact via ⟨1,1,[0,0,0,0,0,0,0,0,2,2,4,4,2,2,2,2]⟩
      [] (by decide +kernel)
  · exact via ⟨1,1,[0,0,0,0,0,3,3,0,0,3,3,3,3,0,0,3]⟩
      [0x13fedcba98765432101340,
       0x13fedcb9a78654321014c0,
       0x14fedcba98765432101818,
       0x15fedcba98765432101821,
       0x15fedcba98765432011822,
       0x15fedcba98765430211824,
       0xefedcba98756432101841,
       0xefedcba98756432011842,
       0xefedcba98756430211844,
       0xdfedcba987654321018c0,
       0xdfedcb9a7865432101940,
       0xdfedcb87a965432101a40,
       0xdfedcb789a65432101c40,
       0xcfedcba98765432102320,
       0xbfedcba98765432102340,
       0xcfedcb9a78654321024a0,
       0xbfedcb9a78654321024c0,
       0x4fecdba98765432102821,
       0x4fecdba98765432012822,
       0x4fecdba98765430212824,
       0x3fedcba987654321028a0,
       0x3fedcb9a7865432102920,
       0x3fedcb87a965432102a20,
       0x3fedcb789a65432102c20,
       0x2fedcba98765432103840,
       0xcfdecba98765432104320,
       0xbfdecba98765432104340,
       0xcfdecb9a78654321044a0,
       0xbfdecb9a78654321044c0,
       0x4fcedba98765432104821,
       0x4fcedba98765432014822,
       0x4fcedba98765430214824,
       0x3fdecba987654321048a0,
       0x3fdecb9a7865432104920,
       0x3fdecb87a965432104a20,
       0x3fdecb789a65432104c20,
       0x2fdecba98765432105840,
       0x1fedcba98765432106820,
       0xfdecb789a65432102318,
       0xfdecb87a965432102498,
       0xfedcb789a65432104318,
       0xfedcb87a965432104498] (by decide +kernel)
  · exact via ⟨0,4,[0,0,0,2,2,2,2,0,0,0,0,2,2,0,0,2]⟩
      [] (by decide +kernel)
  · exact via ⟨0,6,[2,0,0,0,0,2,0,2,2,2,2,4,2,0,0,4]⟩
      [] (by decide +kernel)
  · exact via ⟨0,6,[0,0,0,1,1,2,4,2,2,2,2,0,2,2,0,2]⟩
      [] (by decide +kernel)
  · exact via ⟨0,4,[0,0,0,0,0,2,1,1,2,2,1,1,1,2,0,1]⟩
      [] (by decide +kernel)
  · exact via ⟨0,6,[0,0,0,1,1,2,4,2,2,0,2,2,2,2,0,2]⟩
      [] (by decide +kernel)
  · exact via ⟨0,6,[0,0,0,0,0,2,0,2,2,2,2,4,2,2,0,4]⟩
      [] (by decide +kernel)
  · exact via ⟨1,1,[0,0,0,0,0,0,0,2,2,2,2,2,4,2,2,2]⟩
      [0x5fedcba98765432101818,
       0x4fedcba98765432101821,
       0x4fedcba98765432011822,
       0x4fedcba98765430211824,
       0x4fedcb9a7856432101841,
       0x4fedcb9a7856432011842,
       0x4fedcb9a7856430211844,
       0x3fedcba987654321022c0,
       0x2fedcba98765432102320,
       0x2fedcb789a56432102340,
       0x2fedcb87a9654321024a0,
       0x2fedcb9a78564321024c0,
       0x3fedcb9a7856432102520,
       0x1fedcba987654321028c0,
       0x1fedcb9a7856432102920,
       0x1fedcb87a965432102a40,
       0x1fedcb789a56432102c20,
       0xfedcba98765432103820,
       0xfedcb9a7856432103840,
       0x3fdecba987654321042c0,
       0x2fdecba98765432104320,
       0x2fdecb789a56432104340,
       0x2fdecb87a9654321044a0,
       0x2fdecb9a78564321044c0,
       0x3fdecb9a7856432104520,
       0x1fdecba987654321048c0,
       0x1fdecb9a7856432104920,
       0x1fdecb87a965432104a40,
       0x1fdecb789a56432104c20,
       0xfdecba98765432105820,
       0xfdecb9a7856432105840] (by decide +kernel)
  · exact via ⟨0,6,[4,2,2,1,1,3,2,2,1,1,1,1,1,0,0,0]⟩
      [] (by decide +kernel)
  · exact via ⟨0,6,[4,2,2,1,1,3,2,2,1,1,1,1,1,0,0,0]⟩
      [] (by decide +kernel)
  · exact via ⟨0,5,[3,2,2,1,1,2,1,1,1,1,1,1,1,0,0,0]⟩
      [] (by decide +kernel)
  · exact via ⟨0,4,[2,2,0,0,0,0,2,0,2,0,2,2,2,0,0,0]⟩
      [] (by decide +kernel)
  · exact via ⟨0,6,[0,0,0,1,1,2,4,2,2,4,0,0,2,2,0,2]⟩
      [] (by decide +kernel)

theorem merge0576
    (h0544 : Frontier rows0544) : Frontier rows0576 := by
  refine extend ?_ links0576
  unfold ext0576
  refine put (fetch h0544 19 rfl) ?_
  refine put (fetch h0544 20 rfl) ?_
  refine put (fetch h0544 21 rfl) ?_
  refine put (fetch h0544 22 rfl) ?_
  refine put (fetch h0544 25 rfl) ?_
  refine put (fetch h0544 28 rfl) ?_
  refine put (fetch h0544 29 rfl) ?_
  refine put (fetch h0544 30 rfl) ?_
  refine put (fetch h0544 31 rfl) ?_
  exact noItems

end Eight.Table
