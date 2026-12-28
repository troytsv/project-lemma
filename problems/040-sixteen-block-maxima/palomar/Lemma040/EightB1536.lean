module

public import Lemma040.EightTable

@[expose] public section

namespace Eight.Table
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 12000000

def ext1536 : List Pos := [⟨15,[32872,32880,35200,36352,61440,6177,10305,6168]⟩,
  ⟨5,[32872,32880,35200,36352,61440,6177,10274,18497]⟩,
  ⟨15,[33064,34864,33216,36352,61440,6401,8976,5392]⟩,
  ⟨15,[15,51,197,1793,6401,344,308]⟩,
  ⟨15,[15,51,197,1793,6401,344,354]⟩,
  ⟨15,[15,51,197,1793,6401,344,356]⟩,
  ⟨15,[15,51,197,1793,6401,344,360]⟩]

theorem links1536 : Linked ext1536 rows1536 := by
  unfold rows1536
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, True.intro⟩
  · exact via ⟨0,5,[3,2,2,1,1,1,1,1,2,1,1,1,1,0,0,0]⟩
      [] (by decide +kernel)
  · exact via ⟨0,6,[4,3,3,2,1,1,1,1,2,1,1,1,1,0,0,0]⟩
      [] (by decide +kernel)
  · exact via ⟨0,6,[4,3,2,1,2,2,1,1,2,1,1,1,1,0,0,0]⟩
      [] (by decide +kernel)
  · exact via ⟨0,5,[3,2,2,1,1,1,1,1,2,1,1,1,1,0,0,0]⟩
      [] (by decide +kernel)
  · exact via ⟨0,6,[4,3,2,1,2,2,1,1,2,1,1,1,1,0,0,0]⟩
      [] (by decide +kernel)
  · exact via ⟨0,6,[4,2,4,2,2,0,2,2,2,0,0,0,0,2,0,0]⟩
      [] (by decide +kernel)
  · exact via ⟨0,5,[1,0,0,1,1,1,3,1,2,1,2,0,2,0,1,2]⟩
      [] (by decide +kernel)
  · exact via ⟨0,4,[0,0,0,2,1,1,2,1,1,2,0,0,0,0,2,2]⟩
      [] (by decide +kernel)
  · exact via ⟨0,5,[1,2,0,1,1,1,3,1,2,1,0,0,0,0,3,2]⟩
      [] (by decide +kernel)
  · exact via ⟨0,6,[0,2,0,2,4,2,2,0,2,2,0,0,0,0,4,2]⟩
      [] (by decide +kernel)
  · exact via ⟨0,6,[2,0,0,2,2,2,4,2,0,2,0,0,0,0,2,4]⟩
      [] (by decide +kernel)
  · exact via ⟨0,5,[1,1,0,1,1,1,1,1,1,1,1,1,1,1,2,2]⟩
      [] (by decide +kernel)
  · exact via ⟨0,6,[0,0,0,2,4,4,2,0,2,2,0,0,0,0,4,2]⟩
      [] (by decide +kernel)
  · exact via ⟨0,6,[2,0,0,2,2,2,4,2,0,2,0,0,0,0,2,4]⟩
      [] (by decide +kernel)
  · exact via ⟨0,5,[1,0,0,1,1,1,1,1,2,1,1,1,1,1,3,2]⟩
      [] (by decide +kernel)
  · exact via ⟨0,5,[0,0,0,1,1,1,2,1,1,2,1,1,1,1,2,3]⟩
      [] (by decide +kernel)
  · exact via ⟨2,2,[0,0,0,0,3,3,3,3,3,3,3,3,3,3,6,6]⟩
      [] (by decide +kernel)
  · exact via ⟨1,1,[0,0,0,0,6,0,0,0,6,0,0,0,0,0,6,0]⟩
      [0xafedcba98765432101540,
       0xafedcab98765432101940,
       0xafecdba98765432102540,
       0xafecdab98765432102940,
       0x9fedcba987654321040a8,
       0x12bfa9870e651dc24340c2,
       0x12bfa9870e651dc42340c4,
       0x11bfa98706dc43521e4128,
       0x8fedcba98765432104142,
       0x8fedcba98765431204144,
       0x9efdcba34870652194211,
       0x7fedcba98765432104212,
       0x7fedcba98765431204214,
       0x6fedcba98765432104221,
       0x5fedcba98765432104222,
       0x5fedcba98765431204224,
       0x4fedcba98765432104230,
       0x3fedcba987654321042a0,
       0x2fedcba98765432104320,
       0x138f763549dc0ba21e4610,
       0x1fedcba98765432104620,
       0x138f765349dc0ba21e4a10,
       0x1fedcab98765432104a20,
       0x138f357649dc0ba21e5210,
       0x1febadc98765432105220,
       0x138f537649dc0ba21e6210,
       0x1feabdc98765432106220,
       0xfecdab987654321014a8,
       0xfecdba987654321018a8,
       0xfedcab987654321024a8,
       0xfedcba987654321028a8] (by decide +kernel)
  · exact via ⟨0,5,[1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]⟩
      [0x15fedcba98765432100134,
       0x16fedcba98765432100162,
       0x17fedcba98765432100164,
       0x18fedcba98765432100168,
       0x17fedcba98547631200192,
       0x16fedcba98547631200194,
       0x18fedcba98547631200198,
       0x11fedcba987654321001a2,
       0x11fedcba985476312001a4,
       0x10fedcba987654321001a8,
       0x15fedcba985476312001c2,
       0xffedcba98765432100314,
       0xefedcba98765432100324,
       0xffedcba98547631200342,
       0xefedcba98547631200382,
       0xffedcb9a8765432100514,
       0xefedcb9a8765432100524,
       0xffedcb9a8547631200542,
       0xefedcb9a8547631200582,
       0xffeda9cb8765432100914,
       0xefeda9cb8765432100924,
       0xffeda9cb8547631200942,
       0xefeda9cb8547631200982,
       0xdfedcba98765432100a14,
       0xdfedcba98547631200a42,
       0xdfedcb9a8765432100c14,
       0xdfedcb9a8547631200c42,
       0xffed9acb8765432101114,
       0xefed9acb8765432101124,
       0xffed9acb8547631201142,
       0xefed9acb8547631201182,
       0xdfedbca98765432101214,
       0xdfedbca98547631201242,
       0xdfedbc9a8765432101414,
       0xdfedbc9a8547631201442,
       0xcfedcba98765432102114,
       0x210dcbae5478369f2124,
       0xcfedcba98547631202142,
       0x210dcbae7854396f2182,
       0xcfdecba98765432104114,
       0x201dcbae5478369f4124,
       0xcfdecba98547631204142,
       0x201dcbae7854396f4182,
       0xcdfecba98765432108114,
       0x21dcbae5478369f8124,
       0xcdfecba98547631208142,
       0x21dcbae7854396f8182] (by decide +kernel)
  · exact via ⟨0,7,[5,3,2,1,2,2,1,1,3,2,2,1,1,0,0,0]⟩
      [] (by decide +kernel)
  · exact via ⟨0,6,[4,3,2,1,2,2,1,1,2,1,1,1,1,0,0,0]⟩
      [] (by decide +kernel)
  · exact via ⟨0,6,[4,3,2,1,2,2,1,1,2,1,1,1,1,0,0,0]⟩
      [] (by decide +kernel)
  · exact via ⟨0,6,[4,3,2,1,2,2,1,1,2,1,1,1,1,0,0,0]⟩
      [] (by decide +kernel)
  · exact via ⟨0,5,[3,2,2,1,1,1,1,1,2,1,1,1,1,0,0,0]⟩
      [] (by decide +kernel)
  · exact via ⟨0,6,[4,2,2,1,1,1,1,1,3,2,2,1,1,0,0,0]⟩
      [] (by decide +kernel)
  · exact via ⟨0,6,[4,2,2,1,1,1,1,1,3,2,2,1,1,0,0,0]⟩
      [] (by decide +kernel)
  · exact via ⟨0,6,[4,3,2,1,2,2,1,1,2,1,1,1,1,0,0,0]⟩
      [] (by decide +kernel)
  · exact via ⟨0,5,[3,2,2,1,1,1,1,1,2,1,1,1,1,0,0,0]⟩
      [] (by decide +kernel)
  · exact via ⟨0,7,[3,2,5,2,2,2,1,1,0,4,0,4,0,0,0,0]⟩
      [] (by decide +kernel)
  · exact via ⟨0,6,[4,4,2,2,2,2,2,0,0,2,0,2,0,0,0,0]⟩
      [] (by decide +kernel)
  · exact via ⟨0,4,[2,0,2,0,2,0,0,0,2,2,2,2,0,0,0,0]⟩
      [] (by decide +kernel)
  · exact via ⟨0,6,[4,2,2,1,1,1,1,1,3,1,1,2,2,0,0,0]⟩
      [] (by decide +kernel)

theorem merge1536
    (h0672 : Frontier rows0672)
    (h1344 : Frontier rows1344)
    (h1504 : Frontier rows1504) : Frontier rows1536 := by
  refine extend ?_ links1536
  unfold ext1536
  refine put (fetch h0672 4 rfl) ?_
  refine put (fetch h0672 7 rfl) ?_
  refine put (fetch h1344 0 rfl) ?_
  refine put (fetch h1504 28 rfl) ?_
  refine put (fetch h1504 29 rfl) ?_
  refine put (fetch h1504 30 rfl) ?_
  refine put (fetch h1504 31 rfl) ?_
  exact noItems

end Eight.Table
