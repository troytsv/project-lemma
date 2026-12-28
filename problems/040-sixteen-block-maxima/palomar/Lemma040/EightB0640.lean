module

public import Lemma040.EightTable

@[expose] public section

namespace Eight.Table
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 12000000

def ext0640 : List Pos := [⟨15,[32976,32992,36096,36352,61440,5185,6210,9024]⟩,
  ⟨15,[32976,32992,36096,36352,61440,5185,10306,9348,9024]⟩,
  ⟨5,[32872,32880,35200,36352,61440,6177,6178,8864,10308]⟩,
  ⟨15,[32976,32992,36096,36352,61440,5185,9282,17216]⟩,
  ⟨15,[32872,32880,35200,36352,61440,6177,6178,8864,10264]⟩,
  ⟨5,[32872,32880,35200,36352,61440,6177,6178,8864]⟩,
  ⟨15,[32976,32992,36096,36352,61440,5185,10306,4928]⟩,
  ⟨15,[32976,32992,51456,36352,61440,6209,16962,5440]⟩,
  ⟨15,[32976,32992,51456,36352,61440,6209,16962,10308]⟩,
  ⟨15,[15,23,225,801,7169,1346,1080]⟩,
  ⟨15,[15,23,225,801,7169,1346,1124]⟩,
  ⟨15,[15,23,225,801,7169,1346,1186]⟩,
  ⟨15,[15,23,225,801,7169,1346,1188]⟩,
  ⟨15,[15,23,225,801,7169,1346,1348]⟩,
  ⟨15,[15,23,225,801,7169,1346,1410]⟩,
  ⟨15,[15,23,225,801,7169,1346,1412]⟩,
  ⟨5,[32872,32880,35200,36352,61440,6177,8864,9504,10306]⟩,
  ⟨5,[32872,32880,35200,36352,61440,6177,4800,5440]⟩,
  ⟨5,[32872,32880,35200,36352,61440,6177,8864,9504]⟩,
  ⟨5,[32872,32880,35200,36352,61440,4768,5408]⟩,
  ⟨15,[32872,32880,35200,36352,61440,4768,5440,6177]⟩,
  ⟨5,[32872,32880,35200,36352,61440,4768,5440]⟩,
  ⟨15,[15,23,225,801,7169,1346,2146]⟩,
  ⟨15,[15,23,225,801,7169,1346,2148]⟩,
  ⟨15,[15,23,225,801,7169,1346,2210]⟩,
  ⟨15,[15,23,225,801,7169,1346,2370]⟩,
  ⟨15,[32872,32880,35200,36352,61440,4768,8896,6209]⟩,
  ⟨5,[32872,32880,35200,36352,61440,4768,8896]⟩,
  ⟨15,[15,23,225,801,7169,1346,2434]⟩,
  ⟨15,[15,23,225,801,7169,1346,2436]⟩,
  ⟨15,[15,23,225,801,7169,1346,2690]⟩,
  ⟨15,[15,23,225,801,7169,1346,3106]⟩,
  ⟨15,[15,23,225,801,7169,1346,3108]⟩,
  ⟨15,[15,23,225,801,7169,1346,6178]⟩,
  ⟨15,[15,23,225,801,7169,1346,9250]⟩,
  ⟨15,[32872,32880,35200,36352,61440,6177,4800,4896]⟩,
  ⟨15,[32872,32880,35200,36352,61440,6177,4800,4928]⟩,
  ⟨15,[32872,32880,35200,36352,61440,6177,4800,6168]⟩,
  ⟨5,[32872,32880,35200,36352,61440,6177,6178,10308,4800]⟩,
  ⟨5,[32872,32880,35200,36352,61440,6177,6178,4800]⟩,
  ⟨15,[32872,32880,35200,36352,61440,6177,4800,6210]⟩,
  ⟨15,[32872,32880,35200,36352,61440,6177,4800,8992]⟩,
  ⟨15,[32872,32880,35200,36352,61440,6177,4800,10305]⟩,
  ⟨15,[32872,32880,35200,36352,61440,6177,8864,10306,4800]⟩,
  ⟨15,[32872,32880,35200,36352,61440,6177,8864,10306,4928]⟩,
  ⟨15,[32872,32880,35200,36352,61440,6177,8864,10306,10264]⟩,
  ⟨15,[32872,32880,35200,36352,61440,6177,8864,10306,18466]⟩,
  ⟨5,[32844,32880,35200,36352,61440,6209,6210,8896,10260]⟩,
  ⟨15,[32872,32880,35200,36352,61440,6177,8864,10306,18624]⟩]

theorem links0640 : Linked ext0640 rows0640 := by
  unfold rows0640
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, True.intro⟩
  · exact via ⟨0,5,[1,0,0,1,1,3,2,1,1,1,0,2,1,1,1,2]⟩
      [] (by decide +kernel)
  · exact via ⟨15,15,[19,23,19,0,15,0,4,23,23,23,23,31,21,25,21,6]⟩
      [0x2cfedcba987654321012c0,
       0x2dfedcba98765432101340,
       0x2dfedcb87a9654321014c0,
       0x3fedcba98765431201824,
       0x260acd1b987f5432e2320,
       0x260acd981b7f5432e24a0,
       0x11fedcba98765432102520,
       0x2efedcba98765432102818,
       0x27fecdba98756431022844,
       0x5b4d3fa987c5102e64821,
       0x2ffedcba98765432104822,
       0x3069d7f5432cb10ae84824,
       0x31fedcba987654321048c0,
       0xfedcba98765432104920,
       0x31fedcb87a965432104a40,
       0xfedcb87a965432104c20] (by decide +kernel)
  · exact via ⟨0,6,[0,0,0,1,1,2,2,2,2,1,1,3,1,1,1,4]⟩
      [] (by decide +kernel)
  · exact via ⟨0,7,[2,0,0,0,0,2,2,3,1,2,2,5,2,2,0,3]⟩
      [] (by decide +kernel)
  · exact via ⟨0,6,[0,0,0,1,1,2,4,2,2,2,0,2,2,2,0,2]⟩
      [] (by decide +kernel)
  · exact via ⟨0,6,[0,0,0,1,1,2,4,2,0,2,0,2,2,2,2,2]⟩
      [] (by decide +kernel)
  · exact via ⟨1,1,[0,0,0,0,0,2,2,2,2,2,2,4,2,0,0,4]⟩
      [0x29fedcba98765432101320,
       0x2afedcba98765432101340,
       0x29fedcb87a9654321014a0,
       0x2afedcb87a9654321014c0,
       0x1afedcb9a7865432101520,
       0x17fedcba98765432101540,
       0x2bfedcba98765432101818,
       0x2dfedcba98765432101822,
       0x2dfedcba98765431201824,
       0x2efedcba98765432101842,
       0x2efedcba98765431201844,
       0x20fedcba987564321022a0,
       0x2ffedcba98765432102320,
       0x2ffedcb87a9654321024a0,
       0x30fedcba98765432102841,
       0x4fecdba98756432012842,
       0x4fecdba98756430212844,
       0x3fedcba987654321028a0,
       0x2fedcba987654321028c0,
       0x1fedcba98765432102940,
       0x3fedcb87a965432102a20,
       0x2fedcb87a965432102a40,
       0x1fedcb87a965432102c40,
       0x20fdecba987564321042a0,
       0x2ffdecba98765432104320,
       0x2ffdecb87a9654321044a0,
       0x30fdecba98765432104841,
       0x4fcedba98756432014842,
       0x4fcedba98756430214844,
       0x3fdecba987654321048a0,
       0x2fdecba987654321048c0,
       0x1fdecba98765432104940,
       0x3fdecb87a965432104a20,
       0x2fdecb87a965432104a40,
       0x1fdecb87a965432104c40,
       0xfedcba98765432106840] (by decide +kernel)
  · exact via ⟨0,6,[2,0,0,1,1,4,2,1,1,1,1,2,3,1,0,2]⟩
      [] (by decide +kernel)
  · exact via ⟨0,6,[2,0,0,1,1,4,2,2,0,2,0,2,2,2,0,2]⟩
      [] (by decide +kernel)
  · exact via ⟨0,4,[0,0,0,2,2,2,2,0,0,0,0,2,0,2,0,2]⟩
      [] (by decide +kernel)
  · exact via ⟨0,6,[2,0,0,1,1,4,2,2,0,2,0,2,2,2,0,2]⟩
      [] (by decide +kernel)
  · exact via ⟨0,6,[0,0,0,1,1,2,2,1,1,1,1,2,2,2,2,4]⟩
      [] (by decide +kernel)
  · exact via ⟨0,6,[2,0,0,1,1,4,2,2,0,2,0,2,2,2,0,2]⟩
      [] (by decide +kernel)
  · exact via ⟨0,5,[0,0,0,1,1,2,2,1,1,1,1,2,1,1,1,3]⟩
      [] (by decide +kernel)
  · exact via ⟨0,6,[2,1,0,1,1,4,2,1,0,1,0,3,2,1,1,2]⟩
      [] (by decide +kernel)
  · exact via ⟨0,4,[0,0,0,2,2,2,2,0,0,0,0,2,0,0,2,2]⟩
      [] (by decide +kernel)
  · exact via ⟨0,6,[1,1,0,1,1,4,2,2,0,2,0,2,1,1,2,2]⟩
      [] (by decide +kernel)
  · exact via ⟨2,2,[3,3,3,0,2,0,0,3,3,3,3,4,3,3,3,0]⟩
      [0x2fedcba987654321018c0,
       0x2fedcb87a965432101a40,
       0x2fecdba987654320128c0,
       0x2fecdb87a965432012a40,
       0x1fedcba98765432104818,
       0x3ffdceba98765432014841,
       0x3ffdecba98765432104842,
       0x406d97f5432cb10ea84844,
       0xfedcba987654321048c0,
       0x3f5d97b0c1e6f432a84940,
       0xfedcb87a965432104a40,
       0x3f5d97b1e0c6f432a84c40,
       0x5e97b1d0c6f432a85840,
       0x5e79b1d0c6f4328a6840] (by decide +kernel)
  · exact via ⟨0,6,[0,0,0,1,1,2,2,2,2,1,1,3,1,1,1,4]⟩
      [] (by decide +kernel)
  · exact via ⟨0,5,[1,0,0,1,1,3,2,1,1,1,0,2,1,1,1,2]⟩
      [] (by decide +kernel)
  · exact via ⟨0,5,[1,0,0,0,0,1,2,1,1,1,1,3,1,2,2,2]⟩
      [] (by decide +kernel)
  · exact via ⟨1,1,[0,0,0,0,0,2,0,2,2,2,2,4,2,2,0,4]⟩
      [] (by decide +kernel)
  · exact via ⟨1,1,[0,0,0,0,0,6,6,0,0,0,0,6,0,0,0,6]⟩
      [] (by decide +kernel)
  · exact via ⟨2,2,[3,0,0,0,0,3,0,3,3,3,3,6,6,3,3,6]⟩
      [0x31fedcba987564321012c0,
       0x1e619ec0b8a7f5432d1320,
       0x40fedcba97865432101340,
       0x1e619ec8a0b7f5432d14a0,
       0x40fedcb78a9654321014c0,
       0xffedcba98765432101520,
       0x1cfedcba98765432101822,
       0x1cfedcba98765431201824,
       0xefedcba987654321018c0,
       0xefedcb87a965432101a40,
       0x1d61bdc0a987f5432e2320,
       0x1d61bdc980a7f5432e24a0,
       0x29fedcba98765432102520,
       0xdfedcba98765432102818,
       0x1f61e9b2d0c7f5438a2822,
       0x1f61e9b2d0c7f5483a2824,
       0x41fecdba98756432102841,
       0x15fedcba98765432102842,
       0x15fedcba98765431202844,
       0xcfedcba987654321028c0,
       0xbfedcba98765432102940,
       0xcfedcb87a965432102a40,
       0xbfedcb87a965432102c40,
       0xafedcba98765432103840,
       0x17698dc1b0a7f5432e42a0,
       0xf597dc0ba86f4321e4320,
       0xf597dca80b6f4321e44a0,
       0x9fedcba98765432104520,
       0x1a69e8a1d0c7f5432b4821,
       0x5fdecba98765432104822,
       0x5fdecba98765431204824,
       0x4fedcba987654321048c0,
       0x3fedcba98765432104920,
       0x4fedcb87a965432104a40,
       0x3fedcb87a965432104c20,
       0x2fedcba98765432106840,
       0x1fedcb87a96543210281a,
       0x1fedcb87a96543120281c,
       0xfedcb87a965432102846] (by decide +kernel)
  · exact via ⟨0,5,[1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]⟩
      [0x21fedcba98765432100438,
       0x22fedcba98765432100464,
       0x23fedcba987654321004a2,
       0x24fedcba987654321004a4,
       0x22fedcba76985432100524,
       0x25fedcba98765432100544,
       0x26fedcba98765432100582,
       0x27fedcba98765432100584,
       0x23fedcba76985432100622,
       0x24fedcba76985432100624,
       0x26fedcba76985432100642,
       0x27fedcba76985432100644,
       0x2b210edca987b4365f0682,
       0x2d210edca987b4365f0684,
       0x2efedcba98765432100862,
       0x2ffedcba98765432100864,
       0x30fedcba987654321008a2,
       0x2efedcba76985432100922,
       0x2ffedcba76985432100924,
       0x31fedcba98765432100942,
       0x33210edca987b4365f0944,
       0x34fedcba98765432100982,
       0x35fedcba98765432100984,
       0x30fedcba76985432100a22,
       0x34fedcba76985432100a42,
       0x35fedcba76985432100a44,
       0x36fedcba98765432100a82,
       0x37fedcba98765432100c22,
       0x38fedcba98765432100c24,
       0x2efedbca98765432101062,
       0x2ffedbca98765432101064,
       0x30fedbca987654321010a2,
       0x2efedbca76985432101122,
       0x2ffedbca76985432101124,
       0x31fedbca98765432101142,
       0x33210deca987b4365f1144,
       0x34fedbca98765432101182,
       0x35fedbca98765432101184,
       0x30fedbca76985432101222,
       0x34fedbca76985432101242,
       0x35fedbca76985432101244,
       0x36fedbca98765432101282,
       0x37fedbca98765432101422,
       0x38fedbca98765432101424,
       0x39fedcba98765432101822,
       0x3afedcba98765432102422,
       0x11210edca987b4356f2424,
       0x210ecda987b4365f2822,
       0x210ceda987b4365f3022,
       0x3afdecba98765432104422,
       0x11201edca987b4356f4424,
       0x201ecda987b4365f4822,
       0x201ceda987b4365f5022,
       0x3adfecba98765432108422,
       0x11021edca987b4356f8424,
       0x21ecda987b4365f8822,
       0x21ceda987b4365f9022] (by decide +kernel)
  · exact via ⟨0,6,[4,2,2,1,1,2,1,1,1,1,2,2,2,0,0,0]⟩
      [] (by decide +kernel)
  · exact via ⟨0,6,[4,4,4,2,2,2,0,0,0,0,2,0,0,2,0,0]⟩
      [] (by decide +kernel)
  · exact via ⟨0,7,[5,2,2,1,1,3,2,2,1,1,2,2,2,0,0,0]⟩
      [] (by decide +kernel)
  · exact via ⟨0,4,[2,2,2,2,2,2,0,0,0,0,0,2,0,0,0,0]⟩
      [] (by decide +kernel)
  · exact via ⟨0,7,[5,2,2,1,1,3,2,2,1,1,2,2,2,0,0,0]⟩
      [] (by decide +kernel)
  · exact via ⟨0,7,[5,2,2,1,1,3,2,2,1,1,2,2,2,0,0,0]⟩
      [] (by decide +kernel)
  · exact via ⟨0,6,[4,2,2,1,1,2,1,1,1,1,2,2,2,0,0,0]⟩
      [] (by decide +kernel)

theorem merge0640
    (h0160 : Frontier rows0160)
    (h0192 : Frontier rows0192)
    (h0512 : Frontier rows0512)
    (h0544 : Frontier rows0544)
    (h0576 : Frontier rows0576)
    (h0608 : Frontier rows0608) : Frontier rows0640 := by
  refine extend ?_ links0640
  unfold ext0640
  refine put (fetch h0160 13 rfl) ?_
  refine put (fetch h0160 27 rfl) ?_
  refine put (fetch h0160 30 rfl) ?_
  refine put (fetch h0192 10 rfl) ?_
  refine put (fetch h0192 13 rfl) ?_
  refine put (fetch h0192 16 rfl) ?_
  refine put (fetch h0192 20 rfl) ?_
  refine put (fetch h0512 17 rfl) ?_
  refine put (fetch h0512 21 rfl) ?_
  refine put (fetch h0544 12 rfl) ?_
  refine put (fetch h0544 13 rfl) ?_
  refine put (fetch h0544 14 rfl) ?_
  refine put (fetch h0544 15 rfl) ?_
  refine put (fetch h0544 16 rfl) ?_
  refine put (fetch h0544 17 rfl) ?_
  refine put (fetch h0544 18 rfl) ?_
  refine put (fetch h0576 1 rfl) ?_
  refine put (fetch h0576 4 rfl) ?_
  refine put (fetch h0576 14 rfl) ?_
  refine put (fetch h0576 19 rfl) ?_
  refine put (fetch h0576 21 rfl) ?_
  refine put (fetch h0576 26 rfl) ?_
  refine put (fetch h0576 27 rfl) ?_
  refine put (fetch h0576 28 rfl) ?_
  refine put (fetch h0576 29 rfl) ?_
  refine put (fetch h0576 30 rfl) ?_
  refine put (fetch h0608 0 rfl) ?_
  refine put (fetch h0608 7 rfl) ?_
  refine put (fetch h0608 8 rfl) ?_
  refine put (fetch h0608 9 rfl) ?_
  refine put (fetch h0608 10 rfl) ?_
  refine put (fetch h0608 11 rfl) ?_
  refine put (fetch h0608 12 rfl) ?_
  refine put (fetch h0608 13 rfl) ?_
  refine put (fetch h0608 14 rfl) ?_
  refine put (fetch h0608 15 rfl) ?_
  refine put (fetch h0608 16 rfl) ?_
  refine put (fetch h0608 17 rfl) ?_
  refine put (fetch h0608 18 rfl) ?_
  refine put (fetch h0608 22 rfl) ?_
  refine put (fetch h0608 23 rfl) ?_
  refine put (fetch h0608 24 rfl) ?_
  refine put (fetch h0608 25 rfl) ?_
  refine put (fetch h0608 26 rfl) ?_
  refine put (fetch h0608 27 rfl) ?_
  refine put (fetch h0608 28 rfl) ?_
  refine put (fetch h0608 29 rfl) ?_
  refine put (fetch h0608 30 rfl) ?_
  refine put (fetch h0608 31 rfl) ?_
  exact noItems

end Eight.Table
