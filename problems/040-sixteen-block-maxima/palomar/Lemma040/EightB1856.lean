module

public import Lemma040.EightTable

@[expose] public section

namespace Eight.Table
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 12000000

def ext1856 : List Pos := [⟨14,[15,51,197,337,616,3138]⟩,
  ⟨14,[15,51,197,785,1108,2200]⟩,
  ⟨4,[15,51,197,785,1112,6164]⟩,
  ⟨14,[15,51,197,785,1346,2690]⟩,
  ⟨14,[15,51,197,785,3092,216]⟩,
  ⟨14,[15,51,197,1793,344,2340,402]⟩,
  ⟨14,[15,51,197,1793,2324,1572]⟩,
  ⟨4,[15,51,197,1793,2324,4644]⟩,
  ⟨14,[15,51,449,1601,660,2136,1300]⟩,
  ⟨14,[33072,33216,36352,61440,4865,9473,8784,8864]⟩,
  ⟨14,[15,51,449,3585,582,600]⟩]

theorem links1856 : Linked ext1856 rows1856 := by
  unfold rows1856
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, True.intro⟩
  · exact via ⟨0,6,[4,3,2,2,1,1,1,1,1,2,2,2,0,0,0,0]⟩
      [] (by decide +kernel)
  · exact via ⟨0,5,[3,2,1,1,1,1,1,1,1,2,2,2,0,0,0,0]⟩
      [] (by decide +kernel)
  · exact via ⟨0,5,[3,3,2,2,1,1,1,1,1,1,1,1,0,0,0,0]⟩
      [] (by decide +kernel)
  · exact via ⟨0,5,[1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]⟩
      [0xdfedcba98765432100258,
       0xdfedcba98764532100268,
       0x3fedcba19538472060292,
       0x2fedcba98765432100294,
       0x1fedcba98765432100298,
       0x3fedcba195348720602a2,
       0x2fedcba987645321002a4,
       0x1fedcba987645321002a8,
       0x3fedcba15938472060312,
       0x2fedcba97865432100314,
       0x1fedcba97865432100318,
       0x3fedcba15934872060322,
       0x2fedcba97864532100324,
       0x1fedcba97864532100328,
       0x7fedcba27639851040382,
       0x3fedc953ba18472060452,
       0x2fedc876ba95432100454,
       0x1fedc876ba95432100458,
       0x3fedc953ba14872060462,
       0x2fedc876ba94532100464,
       0x1fedc876ba94532100468,
       0x6fedcb97a865432010492,
       0xfedcba98765432100494,
       0x6fedcb97a8645320104a2,
       0xfedcba987645321004a4,
       0x4fedcb73a6298510404c2,
       0x6fedcb978a65432010512,
       0xfedcba97865432100514,
       0x6fedcb978a64532010522,
       0xfedcba97864532100524,
       0x4fedcb736a29851040542,
       0x9fedcb84a957631020582,
       0x4fedca62b739851040682,
       0x4fedca627b39851040702,
       0x3fedc593ba18472060852,
       0x2fedc786ba95432100854,
       0x1fedc786ba95432100858,
       0x3fedc593ba14872060862,
       0x2fedc786ba94532100864,
       0x1fedc786ba94532100868,
       0x6fedc9b7a865432010892,
       0xfedcab98765432100894,
       0x6fedc9b7a8645320108a2,
       0xfedcab987645321008a4,
       0x4fedc7b3a6298510408c2,
       0x6fedc9b78a65432010912,
       0xfedcab97865432100914,
       0x6fedc9b78a64532010922,
       0xfedcab97864532100924,
       0x4fedc7b36a29851040942,
       0x9fedc8b4a957631020982,
       0x4fedc6a2b739851040a82,
       0x4fedc6a27b39851040b02,
       0x7fedc763ba29851040c42,
       0x9fedca95b847631020c82,
       0x9fedca958b47631020d02,
       0x5fed7cb2a639851041282,
       0x5fed7cb26a39851041302,
       0x5fed7a63cb29851041442,
       0xafedac95b847631021482,
       0xafedac958b47631021502,
       0x5fed76a3cb29851041842,
       0xafeda9c5b847631021882,
       0xafeda9c58b47631021902,
       0x5fe7dcb2a639851042282,
       0x5fe7dcb26a39851042302,
       0x5fe7da63cb29851042442,
       0xafeadc95b847631022482,
       0xafeadc958b47631022502,
       0x5fe7d6a3cb29851042842,
       0xafead9c5b847631022882,
       0xafead9c58b47631022902,
       0x5f7edcb2a639851044282,
       0x5f7edcb26a39851044302,
       0x5f7eda63cb29851044442,
       0xafaedc95b847631024482,
       0xafaedc958b47631024502,
       0x5f7ed6a3cb29851044842,
       0xafaed9c5b847631024882,
       0xafaed9c58b47631024902,
       0x57fedcb2a639851048282,
       0x57fedcb26a39851048302,
       0x57feda63cb29851048442,
       0xaafedc95b847631028482,
       0xaafedc958b47631028502,
       0x57fed6a3cb29851048842,
       0xaafed9c5b847631028882,
       0xaafed9c58b47631028902] (by decide +kernel)
  · exact via ⟨0,4,[2,2,2,2,2,0,2,0,0,2,0,0,0,0,0,0]⟩
      [] (by decide +kernel)
  · exact via ⟨0,4,[1,1,1,2,2,1,1,2,0,3,0,0,0,0,0,0]⟩
      [] (by decide +kernel)
  · exact via ⟨0,5,[3,2,1,1,1,1,1,1,1,2,2,2,0,0,0,0]⟩
      [] (by decide +kernel)
  · exact via ⟨0,4,[2,2,1,1,1,1,1,1,1,1,1,1,0,0,0,0]⟩
      [] (by decide +kernel)
  · exact via ⟨0,4,[2,2,1,1,1,1,2,0,0,2,0,0,2,0,0,0]⟩
      [] (by decide +kernel)
  · exact via ⟨0,4,[0,0,0,0,1,2,2,1,1,1,2,0,2,1,0,1]⟩
      [] (by decide +kernel)
  · exact via ⟨0,4,[0,0,0,0,1,2,2,1,1,1,2,0,2,1,0,1]⟩
      [] (by decide +kernel)
  · exact via ⟨0,8,[2,1,0,0,1,0,2,1,3,3,2,1,4,3,2,3]⟩
      [] (by decide +kernel)
  · exact via ⟨0,7,[1,1,1,1,1,1,2,2,2,2,1,1,2,2,1,2]⟩
      [0x1fedcba98765432101460,
       0x1fedcba98674532101490,
       0xfedcba98547632104461,
       0xfedcba98456732104491] (by decide +kernel)
  · exact via ⟨0,6,[2,0,0,0,3,1,1,1,4,2,2,0,2,2,0,2]⟩
      [] (by decide +kernel)
  · exact via ⟨0,5,[2,0,0,0,1,1,1,1,3,2,1,1,2,1,0,2]⟩
      [] (by decide +kernel)
  · exact via ⟨0,6,[2,0,0,0,1,1,1,1,4,2,2,0,4,2,0,2]⟩
      [] (by decide +kernel)
  · exact via ⟨1,1,[1,0,0,0,1,1,1,1,2,2,1,1,3,2,2,3]⟩
      [] (by decide +kernel)
  · exact via ⟨19,19,[24,0,6,0,0,30,30,42,42,42,24,6,48,42,24,42]⟩
      [0xfedcba98456732104891] (by decide +kernel)
  · exact via ⟨2,2,[3,0,0,0,3,3,3,3,3,6,3,0,3,6,3,3]⟩
      [0xfedcba98456731201862,
       0xfedcba98456732101864,
       0xfedcba98456723101868] (by decide +kernel)
  · exact via ⟨1,1,[0,0,0,0,0,0,3,3,3,3,0,0,3,3,0,3]⟩
      [0x9fedcba98765432101460,
       0x9fedcba98674532101490,
       0x9fedcab98765432101860,
       0x9fedcab98674532101890,
       0x1cfedcba98765432102501,
       0x6fedcba98765432102502,
       0x6fedcba98765431202504,
       0x6fedcba98765413202508,
       0x5fedcba98765432102510,
       0x5fedcba98674532102520,
       0x5fedcba98547632102540,
       0x5fedcba98456732102580,
       0x1cfedcab98765432102901,
       0x6fedcab98765432102902,
       0x6fedcab98765431202904,
       0x6fedcab98765413202908,
       0x5fedcab98765432102910,
       0x5fedcab98674532102920,
       0x5fedcab98547632102940,
       0x5fedcab98456732102980,
       0x4fedcba98765432102d00,
       0x3fedcba98765432103500,
       0x3fedcab98765432103900,
       0x1c908cbafd7564321e6500,
       0x1c908cabfd7564321e6900,
       0xfedcba98456732104461,
       0xfedcba98547632104491,
       0xfedcab98456732104861,
       0xfedcab98547632104891] (by decide +kernel)
  · exact via ⟨0,5,[1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]⟩
      [0x19fedca90b526371480286,
       0x19fedca90b52361748028a,
       0x19fedca90b527163480292,
       0xefedcba98765432100298,
       0x19fedca90b5217364802a2,
       0xefedcba987645231002a4,
       0x19fedca905b26371480306,
       0x19fedca905b2361748030a,
       0x19fedca905b27163480312,
       0xefedcba97865432100318,
       0x19fedca905b21736480322,
       0xefedcba97864523100324,
       0xdfedcba98765432100382,
       0x19fedcb52a906371480446,
       0x19fedcb52a90361748044a,
       0x19fedcb52a907163480452,
       0xefedc876ba95432100458,
       0x19fedcb52a901736480462,
       0xefedc876ba94523100464,
       0xcfedcba98765432100498,
       0xcfedcba987645231004a4,
       0x1cfedcb36510a8972404c2,
       0xcfedcba97865432100518,
       0xcfedcba97864523100524,
       0x1cfedcb36150a897240542,
       0x1cfedc510b36a897240682,
       0x1cfedc5103b6a897240702,
       0x19fedc5b2a906371480846,
       0x19fedc5b2a90361748084a,
       0x19fedc5b2a907163480852,
       0xefedc786ba95432100858,
       0x19fedc5b2a901736480862,
       0xefedc786ba94523100864,
       0xcfedcab98765432100898,
       0xcfedcab987645231008a4,
       0x1cfedc3b6510a8972408c2,
       0xcfedcab97865432100918,
       0xcfedcab97864523100924,
       0x1cfedc3b6150a897240942,
       0x1cfedc150b36a897240a82,
       0x1cfedc1503b6a897240b02,
       0xdfedc876ba95432100c42,
       0xbfedcba98765432101242,
       0x3210ba9ecd76548f1282,
       0x3210ba9ced76548f1302,
       0x3210ecdba976548f1442,
       0x3210cedba976548f1842,
       0xbfecdba98765432102242,
       0x3201ba9ecd76548f2282,
       0x3201ba9ced76548f2302,
       0x3201ecdba976548f2442,
       0x3201cedba976548f2842,
       0xbfcedba98765432104242,
       0x3021ba9ecd76548f4282,
       0x3021ba9ced76548f4302,
       0x3021ecdba976548f4442,
       0x3021cedba976548f4842,
       0xbcfedba98765432108242,
       0x321ba9ecd76548f8282,
       0x321ba9ced76548f8302,
       0x321ecdba976548f8442,
       0x321cedba976548f8842] (by decide +kernel)
  · exact via ⟨0,4,[2,0,2,0,2,0,2,2,2,2,0,0,0,0,0,0]⟩
      [] (by decide +kernel)
  · exact via ⟨0,6,[2,2,2,2,4,2,2,2,0,4,0,0,0,0,0,0]⟩
      [] (by decide +kernel)
  · exact via ⟨0,5,[3,2,1,1,1,1,1,1,1,2,2,2,0,0,0,0]⟩
      [] (by decide +kernel)
  · exact via ⟨0,5,[3,2,1,1,1,1,1,1,1,2,2,2,0,0,0,0]⟩
      [] (by decide +kernel)
  · exact via ⟨0,4,[2,2,1,1,1,1,1,1,1,1,1,1,0,0,0,0]⟩
      [] (by decide +kernel)
  · exact via ⟨0,4,[2,2,1,1,1,1,1,1,1,1,1,1,0,0,0,0]⟩
      [] (by decide +kernel)
  · exact via ⟨0,4,[2,2,1,1,1,1,1,1,1,1,1,1,0,0,0,0]⟩
      [] (by decide +kernel)
  · exact via ⟨0,4,[2,2,1,1,1,1,1,1,1,1,1,1,0,0,0,0]⟩
      [] (by decide +kernel)
  · exact via ⟨0,4,[2,2,1,1,1,1,1,1,1,1,1,1,0,0,0,0]⟩
      [] (by decide +kernel)
  · exact via ⟨0,5,[3,2,1,1,1,1,1,1,1,2,2,2,0,0,0,0]⟩
      [] (by decide +kernel)
  · exact via ⟨0,6,[4,4,2,2,2,2,2,0,0,2,0,0,2,0,0,0]⟩
      [] (by decide +kernel)

theorem merge1856
    (h0992 : Frontier rows0992)
    (h1088 : Frontier rows1088)
    (h1184 : Frontier rows1184)
    (h1408 : Frontier rows1408)
    (h1472 : Frontier rows1472)
    (h1504 : Frontier rows1504)
    (h1728 : Frontier rows1728)
    (h1824 : Frontier rows1824) : Frontier rows1856 := by
  refine extend ?_ links1856
  unfold ext1856
  refine put (fetch h0992 29 rfl) ?_
  refine put (fetch h1088 11 rfl) ?_
  refine put (fetch h1184 5 rfl) ?_
  refine put (fetch h1184 17 rfl) ?_
  refine put (fetch h1184 28 rfl) ?_
  refine put (fetch h1408 1 rfl) ?_
  refine put (fetch h1472 30 rfl) ?_
  refine put (fetch h1504 23 rfl) ?_
  refine put (fetch h1728 12 rfl) ?_
  refine put (fetch h1728 29 rfl) ?_
  refine put (fetch h1824 31 rfl) ?_
  exact noItems

end Eight.Table
