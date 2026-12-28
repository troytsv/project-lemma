module

public import Lemma040.EightTable

@[expose] public section

namespace Eight.Table
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 12000000

def ext1888 : List Pos := [⟨14,[33072,33216,36352,61440,4865,4866,8784,5200]⟩,
  ⟨14,[15,23,225,1793,2338,2372,408]⟩,
  ⟨14,[15,51,197,785,1108,2370,616]⟩,
  ⟨14,[15,51,197,1793,344,2340,898]⟩,
  ⟨14,[15,51,197,1793,344,2340,2434]⟩,
  ⟨14,[35104,33216,36352,61440,4865,8800,10369,9474]⟩,
  ⟨14,[15,51,197,1793,344,2580,1176]⟩,
  ⟨14,[33072,33216,36352,61440,4865,9473,8784,5200]⟩,
  ⟨14,[15,51,449,3585,596,680,774]⟩,
  ⟨14,[15,51,449,3585,596,680,834]⟩,
  ⟨14,[15,51,449,3585,596,680,1098]⟩,
  ⟨14,[15,51,449,3585,596,680,1112]⟩,
  ⟨14,[15,51,449,3585,596,680,1128]⟩,
  ⟨14,[15,51,449,3585,596,680,1218]⟩,
  ⟨14,[15,51,449,3585,596,680,1304]⟩,
  ⟨14,[15,51,449,3585,596,680,1794]⟩,
  ⟨14,[15,51,449,3585,596,680,4674]⟩]

theorem links1888 : Linked ext1888 rows1888 := by
  unfold rows1888
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, True.intro⟩
  · exact via ⟨0,4,[0,0,0,2,1,1,2,1,0,1,1,1,1,1,1,1]⟩
      [] (by decide +kernel)
  · exact via ⟨0,4,[0,0,0,2,1,1,2,1,0,1,1,1,1,1,1,1]⟩
      [] (by decide +kernel)
  · exact via ⟨2,2,[0,0,0,6,3,3,3,3,0,3,3,3,3,3,3,6]⟩
      [0x1fedcba98765432101490,
       0x1fedcba987645321014a0,
       0x7d07b965ecf1a84321850,
       0x7d07b965ecfa184321860,
       0x1fba9edc8765432102290,
       0x1fba9edc87645321022a0,
       0x7d0b7956ecf1a84322850,
       0x7d0b7956ecfa184322860,
       0x7d96507becf1a84324250,
       0x7d96507becfa184324260,
       0x7d9560b7ecf1a84324450,
       0x7d9560b7ecfa184324460,
       0xfedcba98765432104850,
       0xfedcba98764532104860] (by decide +kernel)
  · exact via ⟨0,5,[1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]⟩
      [0xbfedcba98765432100306,
       0xbfedcba9867452310030a,
       0xbfedcba98763254100312,
       0x4fedca904736251b80314,
       0x7fedca903647125b80318,
       0xbfedcba98672345100322,
       0x7fedca903461752b80324,
       0x4fedca904372615b80328,
       0xcfedcba98765432100342,
       0xcfedcba98674523100382,
       0xdfedcba9876543210044a,
       0xefedcba98765432100458,
       0xdfedcba98763254100462,
       0xefedcba98763254100464,
       0xffedcba98765432100468,
       0xdfedcba98674523100486,
       0xdfedcba98672345100492,
       0xffedcba98674523100494,
       0xefedcba98672345100498,
       0xefedcba986745231004a4,
       0x10fedcba987654321004c2,
       0x11fedcba98765432100518,
       0x11fedcba98674523100524,
       0x9fedc510b92a786340642,
       0x9fedc510b297a68340682,
       0x12fedcba98765432100702,
       0xdfedcab9876543210084a,
       0xefedcab98765432100858,
       0xdfedcab98763254100862,
       0xefedcab98763254100864,
       0xffedcab98765432100868,
       0xdfedcab98674523100886,
       0xdfedcab98672345100892,
       0xffedcab98674523100894,
       0xefedcab98672345100898,
       0xefedcab986745231008a4,
       0x10fedcab987654321008c2,
       0x11fedcab98765432100918,
       0x11fedcab98674523100924,
       0x9fedc150b92a786340a42,
       0x9fedc150b297a68340a82,
       0x12fedcab98765432100b02,
       0x13fedcba98765432101242,
       0x13fedcba98674523101282,
       0x210854f7ebdac9631302,
       0x13fecdba98765432102242,
       0x13fecdba98674523102282,
       0x218054f7ebdac9632302,
       0x13fcedba98765432104242,
       0x13fcedba98674523104282,
       0x281054f7ebdac9634302,
       0x13cfedba98765432108242,
       0x13cfedba98674523108282,
       0x821054f7ebdac9638302] (by decide +kernel)
  · exact via ⟨0,6,[4,4,2,2,2,2,2,2,0,2,0,0,0,0,0,0]⟩
      [] (by decide +kernel)
  · exact via ⟨0,5,[3,2,1,1,1,1,1,1,1,2,2,2,0,0,0,0]⟩
      [] (by decide +kernel)
  · exact via ⟨0,4,[2,2,1,1,1,1,1,1,1,1,1,1,0,0,0,0]⟩
      [] (by decide +kernel)
  · exact via ⟨0,5,[3,3,1,1,2,2,1,1,1,1,1,1,0,0,0,0]⟩
      [] (by decide +kernel)
  · exact via ⟨0,4,[2,2,1,1,1,1,1,1,1,1,1,1,0,0,0,0]⟩
      [] (by decide +kernel)
  · exact via ⟨0,4,[2,2,1,1,1,1,1,1,1,1,1,1,0,0,0,0]⟩
      [] (by decide +kernel)
  · exact via ⟨0,4,[2,2,1,1,1,1,1,1,1,1,1,1,0,0,0,0]⟩
      [] (by decide +kernel)
  · exact via ⟨0,5,[3,3,2,2,1,1,1,1,1,1,1,1,0,0,0,0]⟩
      [] (by decide +kernel)
  · exact via ⟨0,5,[2,2,3,2,3,0,1,1,1,1,1,1,0,0,0,0]⟩
      [] (by decide +kernel)
  · exact via ⟨0,6,[2,0,0,0,2,2,2,2,4,2,0,0,2,0,0,4]⟩
      [] (by decide +kernel)
  · exact via ⟨0,5,[0,0,0,0,2,1,3,2,2,1,1,1,2,1,0,2]⟩
      [] (by decide +kernel)
  · exact via ⟨0,7,[1,1,0,0,2,1,2,1,3,2,2,1,2,2,1,3]⟩
      [] (by decide +kernel)
  · exact via ⟨0,6,[0,0,0,0,4,2,4,0,2,2,2,0,2,2,0,2]⟩
      [] (by decide +kernel)
  · exact via ⟨0,8,[0,0,0,0,6,2,4,0,4,2,2,2,2,4,0,2]⟩
      [] (by decide +kernel)
  · exact via ⟨0,4,[1,0,0,0,1,1,1,1,2,1,1,1,1,1,0,2]⟩
      [] (by decide +kernel)
  · exact via ⟨0,8,[2,0,0,0,2,2,2,2,6,2,0,2,4,2,0,4]⟩
      [] (by decide +kernel)
  · exact via ⟨0,5,[0,0,0,0,3,2,2,0,3,1,1,1,1,1,1,2]⟩
      [] (by decide +kernel)
  · exact via ⟨5,5,[9,0,0,0,12,3,12,3,12,12,9,3,12,9,3,9]⟩
      [0x7fedcba987654321012a0,
       0x15fedcba98765432101302,
       0x15fedcba98765431201304,
       0x15fedcba98765413201308,
       0x6fedcba98765432101860,
       0x6fedcba98547632101890,
       0x1cfedcba98765432102501,
       0x5fedcba98765432102502,
       0x5fedcba98765431202504,
       0x5fedcba98765413202508,
       0x4fedcba98765432102520,
       0x4fedcba98547632102580,
       0x3fedcba98765432102910,
       0x3fedcba98547632102940,
       0x2fedcba98765432102d00,
       0x1fedcba98765432103900,
       0x6fba9edc8765432104260,
       0x6fba9edc8547632104290,
       0x3fba9edc8765432104510,
       0x3fba9edc8547632104540,
       0x1fba9edc8765432104700,
       0xfedcba98765432104910,
       0xfedcba98547632104940,
       0x2fba9edc8765432106500] (by decide +kernel)
  · exact via ⟨0,5,[1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]⟩
      [0xffedcba9876543210028a,
       0xefedcba98765432100298,
       0xffedcba987632541002a2,
       0xefedcba987632541002a4,
       0x22fedcba986745231002a8,
       0xdfedcba987654321002c2,
       0x18fedcb81395a470260306,
       0x18fedcb8139570a4260312,
       0x19fedcb52643a071980318,
       0x19fedcb5264371a0980324,
       0xcfedcba98765432100382,
       0xffedcb9a867543210044a,
       0xefedcb9a8675432100458,
       0xffedcb9a8673254100462,
       0xefedcb9a8673254100464,
       0x22fedcb9a8764523100468,
       0xdfedcb9a86754321004c2,
       0x18fedcb18359a470260506,
       0x18fedcb1835970a4260512,
       0x19fedcb25634a071980518,
       0x19fedcb2563471a0980524,
       0xcfedcb9a8675432100542,
       0xdfedc876ba95432100642,
       0xdfedc867b9a5432100682,
       0xbfedcba98765432100702,
       0x18fedc395b81a470260846,
       0x18fedc395b8170a4260852,
       0x19fedc643b52a071980858,
       0x19fedc643b5271a0980864,
       0x18fedc359b18a470260886,
       0x18fedc359b1870a4260892,
       0x19fedc634b25a071980898,
       0x19fedc634b2571a09808a4,
       0xbfedc876ba954321008c2,
       0xafedcba98765432100906,
       0xafedcba98763254100912,
       0x9fedcba98765432100914,
       0x25fedc753642b081a90918,
       0x25fedc75364281b0a90924,
       0xcfedc867b9a5432100a82,
       0xcfedc876ba95432100c42,
       0x3210edcb9a76548f1282,
       0x3210ecdba976548f1442,
       0x3201edcb9a76548f2282,
       0x3201ecdba976548f2442,
       0x3021edcb9a76548f4282,
       0x3021ecdba976548f4442,
       0x321edcb9a76548f8282,
       0x321ecdba976548f8442] (by decide +kernel)
  · exact via ⟨0,5,[3,3,1,1,2,2,1,1,1,1,1,1,0,0,0,0]⟩
      [] (by decide +kernel)
  · exact via ⟨0,5,[3,2,1,1,1,1,2,2,2,1,1,1,0,0,0,0]⟩
      [] (by decide +kernel)
  · exact via ⟨0,6,[4,4,2,2,2,2,2,0,0,2,0,0,2,0,0,0]⟩
      [] (by decide +kernel)
  · exact via ⟨0,5,[3,3,1,1,2,2,1,1,1,1,1,1,0,0,0,0]⟩
      [] (by decide +kernel)
  · exact via ⟨0,5,[3,2,1,1,1,1,2,2,2,1,1,1,0,0,0,0]⟩
      [] (by decide +kernel)
  · exact via ⟨0,5,[3,2,1,1,1,1,2,2,2,1,1,1,0,0,0,0]⟩
      [] (by decide +kernel)
  · exact via ⟨0,5,[1,1,0,0,1,1,2,2,3,1,1,0,1,1,0,3]⟩
      [] (by decide +kernel)
  · exact via ⟨2,2,[1,2,0,0,3,3,3,3,6,3,4,2,2,3,1,6]⟩
      [] (by decide +kernel)
  · exact via ⟨4,4,[3,0,0,0,9,6,9,6,12,9,3,0,6,9,3,12]⟩
      [0xfedcba98765432101892] (by decide +kernel)

theorem merge1888
    (h0416 : Frontier rows0416)
    (h0704 : Frontier rows0704)
    (h1088 : Frontier rows1088)
    (h1408 : Frontier rows1408)
    (h1440 : Frontier rows1440)
    (h1728 : Frontier rows1728)
    (h1856 : Frontier rows1856) : Frontier rows1888 := by
  refine extend ?_ links1888
  unfold ext1888
  refine put (fetch h0416 13 rfl) ?_
  refine put (fetch h0704 19 rfl) ?_
  refine put (fetch h1088 19 rfl) ?_
  refine put (fetch h1408 12 rfl) ?_
  refine put (fetch h1408 14 rfl) ?_
  refine put (fetch h1408 24 rfl) ?_
  refine put (fetch h1440 29 rfl) ?_
  refine put (fetch h1728 26 rfl) ?_
  refine put (fetch h1856 23 rfl) ?_
  refine put (fetch h1856 24 rfl) ?_
  refine put (fetch h1856 25 rfl) ?_
  refine put (fetch h1856 26 rfl) ?_
  refine put (fetch h1856 27 rfl) ?_
  refine put (fetch h1856 28 rfl) ?_
  refine put (fetch h1856 29 rfl) ?_
  refine put (fetch h1856 30 rfl) ?_
  refine put (fetch h1856 31 rfl) ?_
  exact noItems

end Eight.Table
