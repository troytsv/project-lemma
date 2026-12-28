module

public import Lemma040.EightTable

@[expose] public section

namespace Eight.Table
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 12000000

def ext1728 : List Pos := [⟨14,[15,23,225,801,1346,3108,6178]⟩,
  ⟨14,[15,51,197,785,1112,1410,2200]⟩,
  ⟨14,[15,51,197,785,1112,2370,3092]⟩,
  ⟨14,[15,51,197,1793,344,2340,564]⟩,
  ⟨14,[15,51,197,1793,344,2340,2580]⟩,
  ⟨14,[35104,33216,36352,61440,4865,8800,10369,18497]⟩,
  ⟨14,[35104,33216,36352,61440,4865,8800,18497,6210]⟩,
  ⟨14,[35104,33216,36352,61440,4865,8800,18497,6336]⟩,
  ⟨14,[15,51,197,1793,2324,2626,450]⟩,
  ⟨14,[15,51,197,1793,2324,2626,4418]⟩,
  ⟨14,[15,51,197,1793,2324,4628,1106]⟩]

theorem links1728 : Linked ext1728 rows1728 := by
  unfold rows1728
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, True.intro⟩
  · exact via ⟨0,5,[3,3,2,2,1,1,2,1,1,1,1,0,0,0,0,0]⟩
      [] (by decide +kernel)
  · exact via ⟨0,5,[3,3,2,2,1,1,2,1,1,1,1,0,0,0,0,0]⟩
      [] (by decide +kernel)
  · exact via ⟨0,6,[4,3,2,2,1,1,3,2,2,1,1,0,0,0,0,0]⟩
      [] (by decide +kernel)
  · exact via ⟨0,6,[4,2,1,1,1,1,4,2,2,2,2,0,0,0,0,0]⟩
      [] (by decide +kernel)
  · exact via ⟨0,6,[4,2,1,1,1,1,4,2,2,2,2,0,0,0,0,0]⟩
      [] (by decide +kernel)
  · exact via ⟨0,5,[3,2,1,1,1,1,3,1,1,2,2,0,0,0,0,0]⟩
      [] (by decide +kernel)
  · exact via ⟨0,6,[4,3,1,1,2,2,3,1,1,2,2,0,0,0,0,0]⟩
      [] (by decide +kernel)
  · exact via ⟨0,7,[5,4,2,2,2,2,3,1,1,2,2,0,0,0,0,0]⟩
      [] (by decide +kernel)
  · exact via ⟨0,6,[4,3,1,1,2,2,3,1,1,2,2,0,0,0,0,0]⟩
      [] (by decide +kernel)
  · exact via ⟨0,5,[3,2,1,1,1,1,3,1,1,2,2,0,0,0,0,0]⟩
      [] (by decide +kernel)
  · exact via ⟨0,5,[3,2,1,1,1,1,3,1,1,2,2,0,0,0,0,0]⟩
      [] (by decide +kernel)
  · exact via ⟨0,5,[3,3,1,1,2,2,2,1,1,1,1,0,0,0,0,0]⟩
      [] (by decide +kernel)
  · exact via ⟨0,6,[4,4,2,2,2,2,2,1,1,1,1,0,0,0,0,0]⟩
      [] (by decide +kernel)
  · exact via ⟨0,5,[3,3,1,1,2,2,2,1,1,1,1,0,0,0,0,0]⟩
      [] (by decide +kernel)
  · exact via ⟨0,4,[1,1,2,1,2,1,1,2,0,2,0,1,0,0,0,0]⟩
      [] (by decide +kernel)
  · exact via ⟨0,6,[4,4,2,2,2,2,0,2,0,2,0,2,0,0,0,0]⟩
      [] (by decide +kernel)
  · exact via ⟨0,4,[1,0,0,0,0,1,1,2,2,2,1,0,1,0,1,2]⟩
      [] (by decide +kernel)
  · exact via ⟨0,4,[1,0,0,0,0,2,1,2,1,1,1,1,1,1,1,1]⟩
      [] (by decide +kernel)
  · exact via ⟨0,4,[1,0,0,0,0,2,1,1,1,2,1,1,1,1,1,1]⟩
      [] (by decide +kernel)
  · exact via ⟨0,4,[1,0,0,0,0,2,0,2,0,1,2,1,1,2,1,1]⟩
      [] (by decide +kernel)
  · exact via ⟨0,5,[1,0,0,0,0,3,2,1,1,3,1,1,0,2,1,2]⟩
      [] (by decide +kernel)
  · exact via ⟨0,7,[2,1,0,0,0,5,2,2,2,3,2,0,0,2,3,2]⟩
      [] (by decide +kernel)
  · exact via ⟨0,5,[1,0,0,0,0,3,2,2,1,2,2,0,0,2,1,2]⟩
      [] (by decide +kernel)
  · exact via ⟨1,1,[2,0,0,0,0,2,0,2,2,2,2,0,2,2,2,2]⟩
      [0x6fedcba98765432101540,
       0x5fedcba987654321018a0,
       0x6f97865ecdba432101920,
       0x4fedcba98765432101a20,
       0x5f97865ecdba432102540,
       0x3fedcba98765432102a01,
       0x2fedcba98765432102a20,
       0x1cb06e7df85a94321c2b00,
       0x3f97865ecdba4321040c1,
       0x1fedcba98765432104222,
       0x1fedcba98765431204224,
       0x1fedcba98765413204228,
       0x1fedcba98765143204230,
       0x1db60e1cf58a94327d4282,
       0x1db60e1cf58a94372d4284,
       0x1db60e1cf58a94732d4288,
       0x1db60e1cf58a97432d4290,
       0xfedcba987654321042c0,
       0x2f97865ecdba4321044c0,
       0x4f97865ecdba432104540,
       0x1f97865ecdba432104602,
       0x1f97865ecdba431204604,
       0x1f97865ecdba413204608,
       0x1f97865ecdba143204610,
       0x1eb60e7cf58a94321d4a80,
       0x1cbf58a90e67d4321c50c0,
       0x1dbf85a96e01c4327d6202,
       0x1dbf85a96e01c4372d6204,
       0x1dbf85a96e01c4732d6208,
       0x1dbf85a96e01c7432d6210,
       0x1ebf85a96e07c4321d6240,
       0xf97865ecdba432106a00] (by decide +kernel)
  · exact via ⟨0,8,[6,4,2,2,2,2,4,2,2,2,2,0,0,0,0,0]⟩
      [] (by decide +kernel)
  · exact via ⟨0,6,[2,2,2,2,4,2,3,1,0,1,0,2,1,0,0,0]⟩
      [] (by decide +kernel)
  · exact via ⟨0,6,[2,0,0,0,2,2,2,2,4,1,1,0,1,1,0,4]⟩
      [] (by decide +kernel)
  · exact via ⟨0,5,[2,0,0,0,1,1,2,2,3,1,1,0,1,1,0,3]⟩
      [] (by decide +kernel)
  · exact via ⟨0,4,[0,0,0,0,2,2,2,0,2,2,0,0,0,2,0,2]⟩
      [] (by decide +kernel)
  · exact via ⟨0,6,[4,0,0,0,1,1,1,1,4,2,2,0,2,2,0,2]⟩
      [] (by decide +kernel)
  · exact via ⟨5,5,[12,0,0,0,6,6,6,6,18,6,12,0,6,12,6,12]⟩
      [0x3fedcba98765432101450,
       0x2fedcba98765432101460,
       0x2fedcba98547632101490,
       0x1fedcba98765432102260,
       0x1fedcba98547632102290,
       0xfedcba987654321022a0] (by decide +kernel)
  · exact via ⟨0,5,[1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]⟩
      [0x1efedcba98765432100066,
       0x1dfedcba9876543210006c,
       0x27fedca54320789b6100e2,
       0x1cfedcba987654321000e4,
       0x21fedc798510362ba400e8,
       0x22fedca76130b894520146,
       0x23fedca761305894b20164,
       0x27fedca32540789b610262,
       0x1cfedcb87a965432100264,
       0x21fedc751980362ba40268,
       0x1bfedcba9876543210028a,
       0x1afedcba987654321002a8,
       0x19fedcba9876543210030a,
       0x18fedcba98765432100312,
       0x17fedcba98765432100314,
       0x16fedcba98765432100318,
       0x15fedcba98765432100328,
       0x14fedcba98765432100342,
       0x22fedca13760b894520446,
       0x23fedca137605894b20464,
       0x19fedcb87a96543210048a,
       0x18fedcb87a965432100492,
       0x17fedcb87a965432100494,
       0x16fedcb87a965432100498,
       0x15fedcb87a9654321004a8,
       0x14fedcb87a9654321004c2,
       0x13fedcba98765432100512,
       0x12fedcba98765432100514,
       0x11fedcba98765432100518,
       0x1dfedc1a9870b452360846,
       0x10fedcba98765432100864,
       0x20fedc298510b76a3408c2,
       0x20fedc251980b76a340a42,
       0xffedcba98765432100a82,
       0x743210bacde65879f0b02,
       0x743210cdbae65879f0c82,
       0x6fedcba98765432101046,
       0x29fed37c9b82506a141052,
       0x5fedcba98765432101054,
       0x1ffed4398760c12ab51058,
       0x321be7654fadc9081064,
       0x28fed7a54320c89b6110c2,
       0x28fed7a32540c89b611242,
       0x6fecdba98765432102046,
       0x29fe3d7c9b82506a142052,
       0x5fecdba98765432102054,
       0x1ffe4d398760c12ab52058,
       0x32b1e7654fadc9082064,
       0x28fe7da54320c89b6120c2,
       0x28fe7da32540c89b612242,
       0x6fcedba98765432104046,
       0x29f3ed7c9b82506a144052,
       0x5fcedba98765432104054,
       0x1ff4ed398760c12ab54058,
       0x3b21e7654fadc9084064,
       0x28f7eda54320c89b6140c2,
       0x28f7eda32540c89b614242,
       0x6cfedba98765432108046,
       0x293fed7c9b82506a148052,
       0x5cfedba98765432108054,
       0x1f4fed398760c12ab58058,
       0xb321e7654fadc9088064,
       0x287feda54320c89b6180c2,
       0x287feda32540c89b618242] (by decide +kernel)

theorem merge1728
    (h0416 : Frontier rows0416)
    (h1152 : Frontier rows1152)
    (h1408 : Frontier rows1408)
    (h1472 : Frontier rows1472)
    (h1504 : Frontier rows1504) : Frontier rows1728 := by
  refine extend ?_ links1728
  unfold ext1728
  refine put (fetch h0416 12 rfl) ?_
  refine put (fetch h1152 15 rfl) ?_
  refine put (fetch h1152 31 rfl) ?_
  refine put (fetch h1408 5 rfl) ?_
  refine put (fetch h1408 15 rfl) ?_
  refine put (fetch h1408 30 rfl) ?_
  refine put (fetch h1472 4 rfl) ?_
  refine put (fetch h1472 5 rfl) ?_
  refine put (fetch h1504 3 rfl) ?_
  refine put (fetch h1504 10 rfl) ?_
  refine put (fetch h1504 19 rfl) ?_
  exact noItems

end Eight.Table
