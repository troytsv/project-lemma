module

public import Lemma040.EightTable

@[expose] public section

namespace Eight.Table
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 12000000

def ext0928 : List Pos := [⟨13,[15,51,197,338,216]⟩,
  ⟨13,[15,51,197,338,232]⟩,
  ⟨13,[15,51,197,338,408,232]⟩,
  ⟨3,[15,51,197,338,408,420]⟩,
  ⟨13,[15,51,197,338,408,616]⟩,
  ⟨13,[15,51,197,338,408,804,232]⟩,
  ⟨13,[15,51,197,338,408,804,616]⟩]

theorem links0928 : Linked ext0928 rows0928 := by
  unfold rows0928
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, True.intro⟩
  · exact via ⟨0,3,[1,1,1,1,1,1,1,1,1,0,1,0,0,0,0,0]⟩
      [] (by decide +kernel)
  · exact via ⟨0,5,[1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]⟩
      [0x6fedcba987654321000e8,
       0x7fedcba98765432100268,
       0xfedcba98765432100468,
       0xfedcab98765432100868,
       0xfedacb98765432101068,
       0xfeadcb98765432102068,
       0xfaedcb98765432104068,
       0xafedcb98765432108068] (by decide +kernel)
  · exact via ⟨0,5,[1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]⟩
      [0x4fedcba987654321000e8,
       0x5fedcba987654321001a4,
       0x6fedcba98765432100268,
       0xfedcba98765432100324,
       0x6fedcb9a8765432100468,
       0xfedcb9a8765432100524,
       0x6fedc9ba8765432100868,
       0xfedc9ba8765432100924,
       0x6fed9cba8765432101068,
       0xfed9cba8765432101124,
       0x6fe9dcba8765432102068,
       0xfe9dcba8765432102124,
       0x6f9edcba8765432104068,
       0xf9edcba8765432104124,
       0x69fedcba8765432108068,
       0x9fedcba8765432108124] (by decide +kernel)
  · exact via ⟨0,3,[1,1,1,1,1,1,1,1,1,1,0,0,0,0,0,0]⟩
      [] (by decide +kernel)
  · exact via ⟨0,6,[2,2,2,4,0,4,2,2,2,2,0,0,0,0,0,0]⟩
      [] (by decide +kernel)
  · exact via ⟨0,6,[2,4,2,0,4,2,2,2,2,2,0,0,0,0,0,0]⟩
      [] (by decide +kernel)
  · exact via ⟨0,6,[2,2,2,4,2,2,0,4,2,2,0,0,0,0,0,0]⟩
      [] (by decide +kernel)
  · exact via ⟨0,5,[1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]⟩
      [0x3fedcba98765432100258,
       0x3fedcba97863254010264,
       0x2fedcba98765432100268,
       0x1fedcba98765432100294,
       0xfedcba98765432100298,
       0x1fedcba97863254010314,
       0xfedcba97863254010324,
       0x3fedcb9a8765432100458,
       0x3fedcb9a7863254010464,
       0x2fedcb9a8765432100468,
       0x1fedcb9a8765432100494,
       0xfedcb9a8765432100498,
       0x1fedcb9a7863254010514,
       0xfedcb9a7863254010524,
       0x3fedc9ba8765432100858,
       0x3fedc9ba7863254010864,
       0x2fedc9ba8765432100868,
       0x1fedc9ba8765432100894,
       0xfedc9ba8765432100898,
       0x1fedc9ba7863254010914,
       0xfedc9ba7863254010924,
       0x3fed9cba8765432101058,
       0x3fed9cba7863254011064,
       0x2fed9cba8765432101068,
       0x1fed9cba8765432101094,
       0xfed9cba8765432101098,
       0x1fed9cba7863254011114,
       0xfed9cba7863254011124,
       0x3fe9dcba8765432102058,
       0x3fe9dcba7863254012064,
       0x2fe9dcba8765432102068,
       0x1fe9dcba8765432102094,
       0xfe9dcba8765432102098,
       0x1fe9dcba7863254012114,
       0xfe9dcba7863254012124,
       0x3f9edcba8765432104058,
       0x3f9edcba7863254014064,
       0x2f9edcba8765432104068,
       0x1f9edcba8765432104094,
       0xf9edcba8765432104098,
       0x1f9edcba7863254014114,
       0xf9edcba7863254014124,
       0x39fedcba8765432108058,
       0x39fedcba7863254018064,
       0x29fedcba8765432108068,
       0x19fedcba8765432108094,
       0x9fedcba8765432108098,
       0x19fedcba7863254018114,
       0x9fedcba7863254018124] (by decide +kernel)
  · exact via ⟨0,5,[1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]⟩
      [] (by decide +kernel)
  · exact via ⟨0,6,[2,2,2,2,4,0,4,2,2,2,0,0,0,0,0,0]⟩
      [] (by decide +kernel)
  · exact via ⟨0,5,[2,2,2,1,2,1,3,2,2,1,0,0,0,0,0,0]⟩
      [] (by decide +kernel)
  · exact via ⟨0,6,[4,4,4,2,2,2,2,2,0,0,0,0,0,0,0,0]⟩
      [] (by decide +kernel)
  · exact via ⟨0,6,[4,4,2,2,4,2,2,0,2,0,0,0,0,0,0,0]⟩
      [] (by decide +kernel)
  · exact via ⟨0,4,[2,2,2,2,1,1,1,1,0,2,0,0,0,0,0,0]⟩
      [] (by decide +kernel)
  · exact via ⟨0,6,[4,4,4,2,2,2,2,2,0,0,0,0,0,0,0,0]⟩
      [] (by decide +kernel)
  · exact via ⟨0,6,[4,2,4,2,0,2,2,2,2,2,0,0,0,0,0,0]⟩
      [] (by decide +kernel)
  · exact via ⟨0,6,[4,2,4,2,0,2,2,2,2,2,0,0,0,0,0,0]⟩
      [] (by decide +kernel)
  · exact via ⟨0,4,[2,2,2,2,1,1,1,1,0,1,1,0,0,0,0,0]⟩
      [] (by decide +kernel)
  · exact via ⟨0,5,[1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]⟩
      [0x3fedcba987654321000e8,
       0x3fedcba97863254010168,
       0x2fedcba987654321001a8,
       0x1fedcba98765432100268,
       0xfedcba98765432100468,
       0xfedcab98765432100868,
       0xfedacb98765432101068,
       0xfeadcb98765432102068,
       0xfaedcb98765432104068,
       0xafedcb98765432108068] (by decide +kernel)
  · exact via ⟨0,4,[2,2,2,2,1,1,1,1,0,1,1,0,0,0,0,0]⟩
      [] (by decide +kernel)
  · exact via ⟨0,5,[1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]⟩
      [0x8fedcba987654321000e8,
       0x7fedcba98765432100168,
       0x12fedcba978632540101a4,
       0xdfedcba987654321001a8,
       0xefedcba89546731200264,
       0x6fedcba98765432100268,
       0x1fedcba98765432100324,
       0xfedcba98765432100468,
       0xfedcab98765432100868,
       0xfedacb98765432101068,
       0xfeadcb98765432102068,
       0xfaedcb98765432104068,
       0xafedcb98765432108068] (by decide +kernel)
  · exact via ⟨0,5,[2,2,2,1,2,1,3,2,2,1,0,0,0,0,0,0]⟩
      [] (by decide +kernel)
  · exact via ⟨0,5,[1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]⟩
      [0xfedcba98765432100268,
       0xfedcb9a8765432100468] (by decide +kernel)
  · exact via ⟨0,5,[1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]⟩
      [0x17fedcba987654321000d8,
       0x18fedcba987654321000e8,
       0x17fedcba97863254010164,
       0x18fedcba97863254010168,
       0x17fedcba97238650410194,
       0x14fedcba98765432100198,
       0x14fedcba978632540101a4,
       0xffedcba987654321001a8,
       0xefedcba98765432100254,
       0xdfedcba98765432100258,
       0xdfedcba97863254010264,
       0xcfedcba98765432100268,
       0xdfedcba79238650410294,
       0x2fedcba98765432100298,
       0xdfedcba72935086140314,
       0x2fedcba97863254010324,
       0xefedcb9a8765432100454,
       0xdfedcb9a8765432100458,
       0xdfedcb9a7863254010464,
       0xcfedcb9a8765432100468,
       0xdfedcb7a9238650410494,
       0x2fedcb9a8765432100498,
       0xdfedcb7a2935086140514,
       0x2fedcb9a7863254010524,
       0xfedcba98765432100614,
       0xefedc9ba8765432100854,
       0xdfedc9ba8765432100858,
       0xdfedc9ba7863254010864,
       0xcfedc9ba8765432100868,
       0xdfedc7ba9238650410894,
       0x2fedc9ba8765432100898,
       0xdfedc7ba2935086140914,
       0x2fedc9ba7863254010924,
       0xfedcab98765432100a14,
       0xfedca9b8765432100c14,
       0xefed9cba8765432101054,
       0xdfed9cba8765432101058,
       0xdfed9cba7863254011064,
       0xcfed9cba8765432101068,
       0xdfed7cba9238650411094,
       0x2fed9cba8765432101098,
       0xdfed7cba2935086141114,
       0x2fed9cba7863254011124,
       0xfedacb98765432101214,
       0xfedac9b8765432101414,
       0xfeda9cb8765432101814,
       0xefe9dcba8765432102054,
       0xdfe9dcba8765432102058,
       0xdfe9dcba7863254012064,
       0xcfe9dcba8765432102068,
       0xdfe7dcba9238650412094,
       0x2fe9dcba8765432102098,
       0xdfe7dcba2935086142114,
       0x2fe9dcba7863254012124,
       0xfeadcb98765432102214,
       0xfeadc9b8765432102414,
       0xfead9cb8765432102814,
       0xfea9dcb8765432103014,
       0xef9edcba8765432104054,
       0xdf9edcba8765432104058,
       0xdf9edcba7863254014064,
       0xcf9edcba8765432104068,
       0xdf7edcba9238650414094,
       0x2f9edcba8765432104098,
       0xdf7edcba2935086144114,
       0x2f9edcba7863254014124,
       0xfaedcb98765432104214,
       0xfaedc9b8765432104414,
       0xfaed9cb8765432104814,
       0xfae9dcb8765432105014,
       0xfa9edcb8765432106014,
       0xe9fedcba8765432108054,
       0xd9fedcba8765432108058,
       0xd9fedcba7863254018064,
       0xc9fedcba8765432108068,
       0xd7fedcba9238650418094,
       0x29fedcba8765432108098,
       0xd7fedcba2935086148114,
       0x29fedcba7863254018124,
       0xafedcb98765432108214,
       0xafedc9b8765432108414,
       0xafed9cb8765432108814,
       0xafe9dcb8765432109014,
       0xaf9edcb876543210a014,
       0xa9fedcb876543210c014] (by decide +kernel)
  · exact via ⟨0,5,[3,3,3,1,2,2,2,2,0,0,0,0,0,0,0,0]⟩
      [] (by decide +kernel)
  · exact via ⟨0,6,[4,4,4,2,2,2,2,2,0,0,0,0,0,0,0,0]⟩
      [] (by decide +kernel)
  · exact via ⟨0,4,[2,2,2,2,1,1,1,1,2,0,0,0,0,0,0,0]⟩
      [] (by decide +kernel)
  · exact via ⟨0,5,[3,2,3,2,2,2,1,1,0,2,0,0,0,0,0,0]⟩
      [] (by decide +kernel)
  · exact via ⟨0,6,[2,2,2,4,2,2,4,0,2,2,0,0,0,0,0,0]⟩
      [] (by decide +kernel)
  · exact via ⟨0,4,[2,2,2,2,1,1,1,1,1,1,0,0,0,0,0,0]⟩
      [] (by decide +kernel)
  · exact via ⟨0,6,[4,2,4,2,2,0,2,2,2,2,0,0,0,0,0,0]⟩
      [] (by decide +kernel)
  · exact via ⟨0,6,[4,4,4,2,2,2,2,2,0,0,0,0,0,0,0,0]⟩
      [] (by decide +kernel)

theorem merge0928
    (h0896 : Frontier rows0896) : Frontier rows0928 := by
  refine extend ?_ links0928
  unfold ext0928
  refine put (fetch h0896 24 rfl) ?_
  refine put (fetch h0896 25 rfl) ?_
  refine put (fetch h0896 26 rfl) ?_
  refine put (fetch h0896 28 rfl) ?_
  refine put (fetch h0896 29 rfl) ?_
  refine put (fetch h0896 30 rfl) ?_
  refine put (fetch h0896 31 rfl) ?_
  exact noItems

end Eight.Table
