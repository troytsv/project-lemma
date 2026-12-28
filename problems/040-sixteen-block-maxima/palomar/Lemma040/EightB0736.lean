module

public import Lemma040.EightTable

@[expose] public section

namespace Eight.Table
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 12000000

def ext0736 : List Pos := [⟨14,[15,23,225,353,1570,2628,1112]⟩,
  ⟨14,[33184,33216,36352,61440,4737,9345,17153,5378]⟩,
  ⟨4,[33184,33216,36352,61440,4737,9345,17153]⟩,
  ⟨14,[15,23,225,801,1122,1412,2690]⟩,
  ⟨14,[33184,33216,36352,61440,4737,8834,17153,5378]⟩,
  ⟨14,[15,23,225,801,1122,2340,4482]⟩,
  ⟨14,[15,23,225,801,1122,2372,2690]⟩,
  ⟨4,[33184,33216,36352,61440,4737,8834,4868]⟩,
  ⟨14,[15,23,225,801,1122,6180,836]⟩,
  ⟨4,[33184,33216,36352,61440,4737,8834,5378,10497]⟩,
  ⟨14,[33184,33216,36352,61440,4737,8834,5378,17156]⟩,
  ⟨4,[33184,33216,36352,61440,4737,8834,5378]⟩,
  ⟨4,[33184,33216,36352,61440,4737,9345,18689]⟩,
  ⟨14,[15,23,225,801,1346,3108,708]⟩,
  ⟨14,[15,23,225,801,1346,6178,420]⟩,
  ⟨14,[15,23,225,1793,2338,2628,344]⟩,
  ⟨14,[15,23,225,1793,2338,2628,420]⟩,
  ⟨14,[15,23,225,1793,2338,2628,1188]⟩,
  ⟨14,[15,23,225,1793,2338,2628,4388]⟩,
  ⟨14,[33184,33216,36352,61440,4737,9346,17154,5377]⟩,
  ⟨4,[33184,33216,36352,61440,4737,9346,8964,17665,17048]⟩,
  ⟨4,[33184,33216,36352,61440,4737,9346,8964,17665,5220]⟩]

theorem links0736 : Linked ext0736 rows0736 := by
  unfold rows0736
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, True.intro⟩
  · exact via ⟨6,6,[9,10,10,7,7,0,5,0,0,11,11,10,9,11,9,0]⟩
      [0x15fedcba98765432101464,
       0x14fcdeb9a7865431201518,
       0x1580ae29d7f65431bc2861,
       0x15fcdeb9a7865431204262,
       0x14fedcba98765432104298,
       0x14709c1ad8f65432bea019] (by decide +kernel)
  · exact via ⟨0,4,[0,0,0,0,0,2,2,2,2,2,0,0,0,2,0,2]⟩
      [] (by decide +kernel)
  · exact via ⟨0,6,[2,2,0,0,0,1,1,4,2,2,2,0,2,2,0,2]⟩
      [] (by decide +kernel)
  · exact via ⟨0,4,[0,0,0,0,0,2,2,2,2,2,0,0,0,2,0,2]⟩
      [] (by decide +kernel)
  · exact via ⟨7,7,[11,11,7,7,13,0,9,0,0,13,11,11,11,13,11,0]⟩
      [] (by decide +kernel)
  · exact via ⟨9,9,[13,13,13,13,15,0,11,0,0,15,13,13,13,15,13,0]⟩
      [0xfcdeab97865432011862,
       0xfedcba98765432104461] (by decide +kernel)
  · exact via ⟨1,1,[1,2,1,1,1,0,1,0,0,2,2,1,2,2,2,0]⟩
      [] (by decide +kernel)
  · exact via ⟨5,5,[8,8,7,7,7,0,6,0,0,7,8,8,8,8,8,0]⟩
      [0x8bd0e19f765432ac2261,
       0x80db1e97f65432ca2262,
       0x1fedcba98765324102264,
       0x1fedcba98765342102268,
       0x1fedcba98765432102270,
       0xfb9aecd8765432012660,
       0xfa9bced7865432102a60,
       0xfedcba98765432103260,
       0xfcdeab97865432016260] (by decide +kernel)
  · exact via ⟨2,2,[3,3,3,3,3,0,2,0,0,3,3,3,3,3,3,0]⟩
      [0x4fedcba98765432102260,
       0xfcdeab97865432011862,
       0x18bd0e19f765432ac2261,
       0x180db1e97f65432ca2262,
       0x2fedcba98765324102264,
       0x2fedcba98765342102268,
       0x2fedcba98765432102270,
       0x1fb9aecd8765432012660,
       0x1fa9bced7865432102a60,
       0x1fedcba98765432103260,
       0xfedcba98765432104461,
       0x1fcdeab97865432016260] (by decide +kernel)
  · exact via ⟨0,6,[2,2,0,0,0,1,1,4,2,2,2,0,2,2,0,2]⟩
      [] (by decide +kernel)
  · exact via ⟨7,7,[12,12,0,0,18,0,6,0,0,18,12,12,12,18,12,0]⟩
      [] (by decide +kernel)
  · exact via ⟨1,1,[2,2,0,0,2,0,1,1,1,3,3,1,0,2,2,0]⟩
      [0xfedcba98765432101862] (by decide +kernel)
  · exact via ⟨1,1,[0,0,0,0,3,0,0,3,3,3,0,0,0,3,0,3]⟩
      [0x71da0c98f65432eb1862,
       0xfedcba98765432104461] (by decide +kernel)
  · exact via ⟨1,1,[0,2,0,0,2,0,0,2,0,2,2,0,2,4,2,2]⟩
      [0x171da0c98f65432eb1862,
       0xfedcba98765432102905,
       0xfedcba98765423102909,
       0x1fedcba98765432104461] (by decide +kernel)
  · exact via ⟨1,1,[0,3,0,0,0,0,0,0,0,3,3,3,0,3,3,0]⟩
      [] (by decide +kernel)
  · exact via ⟨2,2,[3,3,0,0,0,0,0,3,3,3,3,3,6,3,6,6]⟩
      [0x1fedcba98765342102268,
       0x1fedcba98765432102270,
       0xfedcba98765432102a60] (by decide +kernel)
  · exact via ⟨5,5,[12,12,0,0,0,0,0,6,6,12,12,6,12,6,12,6]⟩
      [0x2fedcba98765324102264,
       0x2fedcba98765342102268,
       0x2fedcba98765432102270,
       0x1fedcba98765432102a60,
       0xfedcba9876524310488c,
       0xfedcba98765423104894,
       0xfedcba98765432104898] (by decide +kernel)
  · exact via ⟨2,2,[0,3,0,0,0,0,0,3,0,6,6,6,3,6,3,3]⟩
      [0xfedcba98765432104461] (by decide +kernel)
  · exact via ⟨1,1,[0,2,0,0,0,0,0,2,2,2,2,2,2,2,2,4]⟩
      [0x25fedcba98765432101501,
       0x13fdecb9a7865432011502,
       0x11fecdb9a8765432011504,
       0x11fecdb9a8765423011508,
       0x11fecdb9a8765243011510,
       0x1b80bd1ac7f654329e1902,
       0x2571da0c98f65432eb1d00,
       0x10fedcba98765432102260,
       0x16fdceba97865432102301,
       0x1cfdceba97865430122304,
       0x1cfdceba97865403122308,
       0x1cfdceba97865043122310,
       0xffedcba98765432102501,
       0x9fedcba98765432102901,
       0x1681ca0e97f65432db2b00,
       0x8fedcba98765432103500,
       0xf71da0c98f65432eb3900,
       0x1bf9baedc7865432014501,
       0x1380e91ca7f65432db5500,
       0x71da0c98f65432eb2261,
       0x4fedcba98765324102264,
       0x4fedcba98765342102268,
       0x4fedcba98765432102270,
       0x1fedcba98765432104461] (by decide +kernel)
  · exact via ⟨0,5,[1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]⟩
      [0x22fedcba98765432100158,
       0x23fedcba987654321001a4,
       0x20fedc8ba57694310201c2,
       0x16fedc8b9765a4302101c4,
       0x22fedcba89756431200238,
       0x16fedc8b796a54320102a2,
       0x20fedc8b5a7964301202a4,
       0x23fedcba897564312002c2,
       0x19fedc8a657b9432010382,
       0x19fedc8a5679b430210384,
       0x19fedc87b9a65432010462,
       0x19fedc879ba56430210464,
       0x24fedcba987654321004a4,
       0x24fedcba897564312004c2,
       0x23fedcb765a98432100524,
       0x16fedc86a5b79432010542,
       0x20fedc8796b5a430120544,
       0x24fedcb765a98432100584,
       0x20fedc8769ba5431020622,
       0x16fedc865ab97430210624,
       0x23fedcb756a89431200642,
       0x24fedcb756a89431200682,
       0x13fedc1b924a3875060982,
       0x1543210ba9cde6578f0984,
       0x1543210b9aced6587f0a82,
       0x13fedc1b2943a870560a84,
       0x13fedc14a3b92875060c22,
       0x1543210cdeba96578f0c24,
       0x1543210cedb9a6587f0c42,
       0x13fedc143ab29870560c44,
       0x1f43210decab96587f0c82,
       0x1f43210dcea9b6578f0c84,
       0x25fedcba98765432101124,
       0x1e43201ba9ecd6587f1142,
       0x1e43201edcb9a6578f1144,
       0x43201ba9cde6578f1184,
       0x1e43201ecdba96587f1222,
       0x1e43201b9aedc6578f1224,
       0x25fedcba89756431201242,
       0x43201b9aced6587f1282,
       0x43201cdeba96578f1424,
       0x43201cedb9a6587f1442,
       0x25fecdba98765432102124,
       0x1e43021ba9ecd6587f2142,
       0x1e43021edcb9a6578f2144,
       0x43021ba9cde6578f2184,
       0x1e43021ecdba96587f2222,
       0x1e43021b9aedc6578f2224,
       0x25fecdba89756431202242,
       0x43021b9aced6587f2282,
       0x43021cdeba96578f2424,
       0x43021cedb9a6587f2442,
       0x25fcedba98765432104124,
       0x1e40321ba9ecd6587f4142,
       0x1e40321edcb9a6578f4144,
       0x40321ba9cde6578f4184,
       0x1e40321ecdba96587f4222,
       0x1e40321b9aedc6578f4224,
       0x25fcedba89756431204242,
       0x40321b9aced6587f4282,
       0x40321cdeba96578f4424,
       0x40321cedb9a6587f4442,
       0x25cfedba98765432108124,
       0x1e04321ba9ecd6587f8142,
       0x1e04321edcb9a6578f8144,
       0x4321ba9cde6578f8184,
       0x1e04321ecdba96587f8222,
       0x1e04321b9aedc6578f8224,
       0x25cfedba89756431208242,
       0x4321b9aced6587f8282,
       0x4321cdeba96578f8424,
       0x4321cedb9a6587f8442] (by decide +kernel)
  · exact via ⟨0,6,[4,4,4,2,2,2,0,0,2,0,0,2,0,0,0,0]⟩
      [] (by decide +kernel)
  · exact via ⟨0,4,[2,2,2,2,2,0,2,0,2,0,0,0,0,0,0,0]⟩
      [] (by decide +kernel)
  · exact via ⟨0,5,[1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]⟩
      [0x1fedcba98765432100138,
       0xfedcba98765432100158,
       0xfedcba98675432100198,
       0x1efeda7cb59864310201c2,
       0x1efed7acb59864301201c4,
       0xfedcb765a98432100238,
       0x1bfedb9c78a65432010262,
       0x1bfed9bc78a65430210264,
       0x1bfedb9c786a54320102a2,
       0x1bfed9bc786a54302102a4,
       0x1bfedb9a65c78432010342,
       0x1bfed9ba65c78430210344,
       0x1bfedb9a657c8432010382,
       0x1bfed9ba657c8430210384,
       0xfedcb675a98432100438,
       0x1bfedb97c8a65432010462,
       0x1bfed9b7c8a65430210464,
       0x1bfedb97c86a54320104a2,
       0x1bfed9b7c86a54302104a4,
       0x1bfedb96a5c78432010542,
       0x1bfed9b6a5c78430210544,
       0x1bfedb96a57c8432010582,
       0x1bfed9b6a57c8430210584,
       0x1efeda7986cb5431020622,
       0x1efed7a986cb5430120624,
       0x24fed97cb5a68430210944,
       0x24fed97cb56a8430210984,
       0x24fed97a68cb5430210a24,
       0x28fedcba98765432100a44,
       0x28fedcba98675432100a84,
       0x24fed976a8cb5430210c24,
       0x28fedcb9a8765432100c44,
       0x28fedcb9a8675432100c84,
       0x24fed79cb5a68432011142,
       0x24fed79cb56a8432011182,
       0x24fed79a68cb5432011222,
       0x28fedbca98765431201242,
       0x28fedbca98675431201282,
       0x24fed796a8cb5432011422,
       0x28fedbc9a8765431201442,
       0x28fedbc9a8675431201482,
       0x1d43120ba9edc6587f2142,
       0x1d43102ba9edc6578f2144,
       0x1d43120ba9dec6587f2182,
       0x1d43102ba9dec6578f2184,
       0x1d43120edcba96587f2222,
       0x1d43102edcba96578f2224,
       0x1d43120decba96587f2422,
       0x1d43102decba96578f2424,
       0x1d41320ba9edc6587f4142,
       0x1d41302ba9edc6578f4144,
       0x1d41320ba9dec6587f4182,
       0x1d41302ba9dec6578f4184,
       0x1d41320edcba96587f4222,
       0x1d41302edcba96578f4224,
       0x1d41320decba96587f4422,
       0x1d41302decba96578f4424,
       0x1d14320ba9edc6587f8142,
       0x1d14302ba9edc6578f8144,
       0x1d14320ba9dec6587f8182,
       0x1d14302ba9dec6578f8184,
       0x1d14320edcba96587f8222,
       0x1d14302edcba96578f8224,
       0x1d14320decba96587f8422,
       0x1d14302decba96578f8424] (by decide +kernel)
  · exact via ⟨0,6,[4,4,4,2,2,2,0,0,2,0,0,2,0,0,0,0]⟩
      [] (by decide +kernel)
  · exact via ⟨0,4,[2,2,2,2,2,0,0,2,2,0,0,0,0,0,0,0]⟩
      [] (by decide +kernel)
  · exact via ⟨0,6,[4,2,2,1,1,2,2,2,2,2,2,0,0,0,0,0]⟩
      [] (by decide +kernel)
  · exact via ⟨0,6,[4,2,2,1,1,2,2,2,2,2,2,0,0,0,0,0]⟩
      [] (by decide +kernel)
  · exact via ⟨0,6,[2,2,0,0,0,1,1,4,2,2,2,0,2,2,0,2]⟩
      [] (by decide +kernel)
  · exact via ⟨2,2,[3,3,3,3,2,0,1,0,0,4,4,3,4,4,3,0]⟩
      [] (by decide +kernel)
  · exact via ⟨0,4,[0,0,0,0,0,2,2,2,2,2,0,0,0,2,0,2]⟩
      [] (by decide +kernel)
  · exact via ⟨2,2,[3,3,6,0,0,0,0,0,3,6,3,3,3,6,3,0]⟩
      [] (by decide +kernel)
  · exact via ⟨4,4,[6,12,3,0,0,0,3,3,0,15,6,6,12,9,0,3]⟩
      [] (by decide +kernel)

theorem merge0736
    (h0032 : Frontier rows0032)
    (h0256 : Frontier rows0256)
    (h0288 : Frontier rows0288)
    (h0320 : Frontier rows0320)
    (h0384 : Frontier rows0384)
    (h0416 : Frontier rows0416)
    (h0704 : Frontier rows0704) : Frontier rows0736 := by
  refine extend ?_ links0736
  unfold ext0736
  refine put (fetch h0032 29 rfl) ?_
  refine put (fetch h0256 31 rfl) ?_
  refine put (fetch h0288 8 rfl) ?_
  refine put (fetch h0288 9 rfl) ?_
  refine put (fetch h0288 10 rfl) ?_
  refine put (fetch h0288 29 rfl) ?_
  refine put (fetch h0320 10 rfl) ?_
  refine put (fetch h0320 23 rfl) ?_
  refine put (fetch h0320 30 rfl) ?_
  refine put (fetch h0384 16 rfl) ?_
  refine put (fetch h0384 24 rfl) ?_
  refine put (fetch h0384 29 rfl) ?_
  refine put (fetch h0416 5 rfl) ?_
  refine put (fetch h0416 10 rfl) ?_
  refine put (fetch h0416 17 rfl) ?_
  refine put (fetch h0704 25 rfl) ?_
  refine put (fetch h0704 26 rfl) ?_
  refine put (fetch h0704 27 rfl) ?_
  refine put (fetch h0704 28 rfl) ?_
  refine put (fetch h0704 29 rfl) ?_
  refine put (fetch h0704 30 rfl) ?_
  refine put (fetch h0704 31 rfl) ?_
  exact noItems

end Eight.Table
