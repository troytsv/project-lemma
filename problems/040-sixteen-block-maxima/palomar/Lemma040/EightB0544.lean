module

public import Lemma040.EightTable

@[expose] public section

namespace Eight.Table
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 12000000

def ext0544 : List Pos := [⟨9,[15,23,225,353,3585,12801,50177]⟩,
  ⟨5,[15,23,225,801,3137]⟩,
  ⟨16,[15,23,225,801,3137,5377]⟩,
  ⟨9,[15,23,225,801,3137,5377,57345]⟩]

theorem links0544 : Linked ext0544 rows0544 := by
  unfold rows0544
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, True.intro⟩
  · exact via ⟨0,0,[]⟩
      [0x2fedcba98765432100000,
       0x3fedcba9876543210e001] (by decide +kernel)
  · exact via ⟨0,6,[4,2,2,1,1,2,2,1,2,1,1,1,1,1,0,0]⟩
      [] (by decide +kernel)
  · exact via ⟨0,7,[4,2,2,1,1,2,2,1,2,1,2,1,2,1,1,0]⟩
      [] (by decide +kernel)
  · exact via ⟨0,0,[]⟩
      [0xfedcba98765432100000] (by decide +kernel)
  · exact via ⟨0,7,[3,2,2,1,1,2,2,1,2,1,2,1,1,1,1,1]⟩
      [] (by decide +kernel)
  · exact via ⟨0,0,[]⟩
      [0xfedcba98765432100000] (by decide +kernel)
  · exact via ⟨0,0,[]⟩
      [0x4fedcba98765432100000,
       0x2fedcba98765432105401,
       0x2fedcab98765432105801,
       0x2fecdba98765432106401,
       0x2fecdab98765432106801,
       0x2efdcba98765432109401,
       0x2efdcab98765432109801,
       0x2efcdba9876543210a401,
       0x2efcdab9876543210a801,
       0xfedcba9876543210c401,
       0xfedcab9876543210c801,
       0xfebadc7698543210d001,
       0xfeabdc7698543210e001] (by decide +kernel)
  · exact via ⟨0,6,[3,2,2,1,1,2,2,1,1,1,1,1,1,1,1,0]⟩
      [] (by decide +kernel)
  · exact via ⟨0,0,[]⟩
      [0xfedcba98765432100000,
       0xbcfedba98765432108501,
       0xbcfedba89765432108601,
       0xbcfedab98765432108901,
       0xbcfedab89765432108a01,
       0x2bfeadc76985432109101,
       0x2bfeadc67985432109201,
       0x2bfea76dc958432109401,
       0x2bfea67dc958432109801,
       0x2bfaedc7698543210a101,
       0x2bfaedc6798543210a201,
       0x2bfae76dc95843210a401,
       0x2bfae67dc95843210a801,
       0x88765fedcba943210b001,
       0x2bafedc7698543210c101,
       0x2bafedc6798543210c201,
       0x2bafe76dc95843210c401,
       0x2bafe67dc95843210c801,
       0x88675fedcba943210d001,
       0x88657fedcba943210e001] (by decide +kernel)
  · exact via ⟨0,0,[]⟩
      [0xafedcba98765432100000,
       0x8fedcba98765432101501,
       0x8fedcba89765432101601,
       0x8fedcab98765432101901,
       0x8fedcab89765432101a01,
       0x8fecdba98765432102501,
       0x8fecdba89765432102601,
       0x8fecdab98765432102901,
       0x8fecdab89765432102a01,
       0x2fedcba98765432103101,
       0x2fedcba89765432103201,
       0x2fedc98ba756432103401,
       0x2fedc89ba756432103801,
       0x8fcedba98765432104501,
       0x8fcedba89765432104601,
       0x8fcedab98765432104901,
       0x8fcedab89765432104a01,
       0x2fdecba98765432105101,
       0x2fdecba89765432105201,
       0x2fdec98ba756432105401,
       0x2fdec89ba756432105801,
       0x2fdceba98765432106101,
       0x2fdceba89765432106201,
       0x2fdce98ba756432106401,
       0x2fdce89ba756432106801,
       0xfedcba98765432107001,
       0x8cfedba98765432108501,
       0x8cfedba89765432108601,
       0x8cfedab98765432108901,
       0x8cfedab89765432108a01,
       0x2dfecba98765432109101,
       0x2dfecba89765432109201,
       0x2dfec98ba756432109401,
       0x2dfec89ba756432109801,
       0x2dfceba9876543210a101,
       0x2dfceba8976543210a201,
       0x2dfce98ba75643210a401,
       0x2dfce89ba75643210a801,
       0xefdcba9876543210b001,
       0x2dcfeba9876543210c101,
       0x2dcfeba8976543210c201,
       0x2dcfe98ba75643210c401,
       0x2dcfe89ba75643210c801,
       0xedfcba9876543210d001,
       0xedcfba9876543210e001] (by decide +kernel)
  · exact via ⟨0,4,[2,2,2,2,2,2,0,0,0,0,2,0,0,0,0,0]⟩
      [] (by decide +kernel)
  · exact via ⟨0,7,[5,2,2,1,1,3,2,2,1,1,2,2,2,0,0,0]⟩
      [] (by decide +kernel)
  · exact via ⟨0,4,[2,2,2,2,2,2,0,0,0,0,2,0,0,0,0,0]⟩
      [] (by decide +kernel)
  · exact via ⟨0,7,[5,2,2,1,1,3,2,2,1,1,2,2,2,0,0,0]⟩
      [] (by decide +kernel)
  · exact via ⟨0,6,[4,2,2,1,1,2,1,1,1,1,2,2,2,0,0,0]⟩
      [] (by decide +kernel)
  · exact via ⟨0,6,[4,2,2,1,1,2,1,1,1,1,2,2,2,0,0,0]⟩
      [] (by decide +kernel)
  · exact via ⟨0,4,[2,2,2,1,1,0,2,0,2,0,2,0,0,0,0,0]⟩
      [] (by decide +kernel)
  · exact via ⟨0,4,[2,2,0,0,0,2,2,2,2,0,2,0,0,0,0,0]⟩
      [] (by decide +kernel)
  · exact via ⟨0,6,[2,2,2,0,0,2,2,2,4,2,4,0,0,0,0,0]⟩
      [] (by decide +kernel)
  · exact via ⟨0,6,[0,0,0,1,1,4,2,2,2,2,2,0,4,0,0,2]⟩
      [] (by decide +kernel)
  · exact via ⟨0,4,[0,0,0,2,2,2,2,0,0,0,0,2,2,0,0,2]⟩
      [] (by decide +kernel)
  · exact via ⟨0,6,[2,0,0,1,1,4,2,1,1,1,1,2,4,0,0,2]⟩
      [] (by decide +kernel)
  · exact via ⟨0,4,[0,0,0,2,2,2,2,0,0,0,0,2,2,0,0,2]⟩
      [] (by decide +kernel)
  · exact via ⟨0,4,[0,0,0,0,0,2,1,1,2,2,1,1,1,2,0,1]⟩
      [] (by decide +kernel)
  · exact via ⟨0,5,[0,0,1,1,1,2,3,1,1,1,1,1,2,1,0,2]⟩
      [] (by decide +kernel)
  · exact via ⟨2,2,[0,2,3,0,5,0,3,3,3,3,3,0,0,3,3,3]⟩
      [0xfedcba98765432102320,
       0xfedcb9a78654321024a0] (by decide +kernel)
  · exact via ⟨0,6,[0,0,0,1,1,2,4,3,1,1,1,2,2,2,0,2]⟩
      [] (by decide +kernel)
  · exact via ⟨0,5,[0,0,0,1,1,2,3,1,1,1,1,1,2,1,1,2]⟩
      [] (by decide +kernel)
  · exact via ⟨3,3,[0,1,3,0,8,0,5,5,5,5,5,0,0,5,5,7]⟩
      [0x4fedcba98765432102320,
       0x4fedcb9a78654321024a0,
       0x2fedcba98765432102844,
       0x1fedcba987654321028c0,
       0x1fedcb9a7865432102940,
       0x1fedcb87a965432102a40,
       0x1fedcb789a65432102c40,
       0x4fdecba98765432104320,
       0x4fdecb9a78654321044a0,
       0x2fdecba98765432104844,
       0x1fdecba987654321048c0,
       0x1fdecb9a7865432104940,
       0x1fdecb87a965432104a40,
       0x1fdecb789a65432104c40,
       0xfedcba98765432106840] (by decide +kernel)
  · exact via ⟨0,4,[0,0,0,0,0,2,1,1,2,2,1,1,1,2,0,1]⟩
      [] (by decide +kernel)
  · exact via ⟨0,6,[2,0,0,1,1,2,4,1,1,1,1,2,2,2,0,2]⟩
      [] (by decide +kernel)
  · exact via ⟨0,5,[1,0,0,1,1,3,2,1,1,1,1,1,1,2,0,2]⟩
      [] (by decide +kernel)

theorem merge0544
    (h0224 : Frontier rows0224)
    (h0512 : Frontier rows0512) : Frontier rows0544 := by
  refine extend ?_ links0544
  unfold ext0544
  refine put (fetch h0224 12 rfl) ?_
  refine put (fetch h0512 28 rfl) ?_
  refine put (fetch h0512 29 rfl) ?_
  refine put (fetch h0512 31 rfl) ?_
  exact noItems

end Eight.Table
