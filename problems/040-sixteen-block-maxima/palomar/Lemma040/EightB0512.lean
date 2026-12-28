module

public import Lemma040.EightTable

@[expose] public section

namespace Eight.Table
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 12000000

def ext0512 : List Pos := [⟨15,[32976,32992,36096,36352,61440,5185,10305,17474]⟩,
  ⟨5,[32976,32992,36096,36352,61440,5185,9282,6212]⟩,
  ⟨15,[32976,32992,36096,36352,61440,5185,6210,25664]⟩,
  ⟨15,[32976,32992,36096,36352,61440,5185,9282,4928]⟩,
  ⟨15,[32976,32992,36096,36352,61440,5185,9282,21632]⟩,
  ⟨15,[15,23,225,801,3137,344]⟩,
  ⟨15,[15,23,225,801,3137,834]⟩,
  ⟨15,[15,23,225,801,3137,1314]⟩,
  ⟨15,[15,23,225,801,3137,1410]⟩,
  ⟨15,[15,23,225,801,3137,4418,344]⟩,
  ⟨15,[15,23,225,801,3137,4418,600]⟩,
  ⟨15,[15,23,225,801,3137,4418,836]⟩,
  ⟨15,[15,23,225,801,3137,4418,1314]⟩,
  ⟨15,[15,23,225,801,3137,4418,1316]⟩,
  ⟨15,[15,23,225,801,3137,4418,1348]⟩,
  ⟨15,[15,23,225,801,3137,4418,1410]⟩,
  ⟨15,[15,23,225,801,3137,4418,1412]⟩,
  ⟨15,[15,23,225,801,3137,4418,1570]⟩,
  ⟨15,[15,23,225,801,3137,4418,1602]⟩,
  ⟨15,[15,23,225,801,3137,4418,1604]⟩,
  ⟨15,[15,23,225,801,3137,4418,1666]⟩,
  ⟨15,[15,23,225,801,3137,4418,3106]⟩,
  ⟨15,[15,23,225,801,3137,4418,4420]⟩,
  ⟨15,[15,23,225,801,3137,4418,4674]⟩,
  ⟨15,[15,23,225,801,3137,4418,4676]⟩,
  ⟨15,[15,23,225,801,3137,4418,5154]⟩,
  ⟨15,[32976,32992,51456,36352,61440,6209,17025,6274]⟩,
  ⟨15,[32976,32992,51456,36352,61440,6209,17025,10370]⟩,
  ⟨5,[32976,32992,51456,36352,61440,6209,17025]⟩,
  ⟨15,[32976,32992,51456,36352,61440,6209,6210,4992]⟩,
  ⟨15,[32976,32992,51456,36352,61440,6209,6210,10288]⟩,
  ⟨15,[32976,32992,51456,36352,61440,6209,6210,10372]⟩,
  ⟨15,[32976,32992,51456,36352,61440,6209,6210,10880]⟩,
  ⟨15,[32976,32992,51456,36352,61440,6209,6210,21120]⟩,
  ⟨5,[32976,32992,51456,36352,61440,6209,6210,17027]⟩]

theorem links0512 : Linked ext0512 rows0512 := by
  unfold rows0512
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, True.intro⟩
  · exact via ⟨1,1,[0,0,0,0,0,0,6,0,0,0,0,6,6,0,0,6]⟩
      [0x1dfedcba98765432101380,
       0x1dfedcb9a8765432101580,
       0x60dba1ec7f5432982340,
       0x60dbae1c7f5432982540,
       0x1efedcba98765432102830,
       0x1ffedcba98765432102884,
       0x1ffedcba98765423102888,
       0x20fedcba98765432102a80,
       0x20fedcb9a8765432102c80,
       0x16c2ba1d07f543e984244,
       0x16c2ba1d07f54e3984248,
       0x16c2bad107f543e984444,
       0x16c2bad107f54e3984448,
       0x26c1baed07f5432984640,
       0x21fedcba98765432105280,
       0x21fedcb9a8765432105480,
       0x4ace761d0bf9832546240,
       0x4ace76d10bf9832546440,
       0x22fedcba98764532104283,
       0x22fedcb9a8764532104483] (by decide +kernel)
  · exact via ⟨0,7,[2,1,0,0,0,0,2,1,2,2,2,5,3,0,2,4]⟩
      [] (by decide +kernel)
  · exact via ⟨0,4,[0,0,0,0,2,2,2,2,0,0,0,2,2,0,0,2]⟩
      [] (by decide +kernel)
  · exact via ⟨0,4,[0,0,0,0,2,2,2,2,0,0,0,2,0,2,0,2]⟩
      [] (by decide +kernel)
  · exact via ⟨0,6,[2,2,0,0,1,1,4,2,0,0,0,4,2,2,0,2]⟩
      [] (by decide +kernel)
  · exact via ⟨0,7,[1,1,2,0,0,0,3,1,2,1,1,5,2,2,2,3]⟩
      [] (by decide +kernel)
  · exact via ⟨0,7,[1,1,0,0,0,0,3,1,2,3,1,5,2,2,2,3]⟩
      [] (by decide +kernel)
  · exact via ⟨0,7,[2,1,0,0,0,0,2,1,2,2,2,5,3,0,2,4]⟩
      [] (by decide +kernel)
  · exact via ⟨1,1,[0,0,0,0,0,0,0,0,0,0,6,0,6,6,0,0]⟩
      [] (by decide +kernel)
  · exact via ⟨1,1,[0,0,0,0,0,0,3,3,0,0,0,3,3,3,3,6]⟩
      [0x7fedcba98765432101340,
       0x7fedcba98675432011380,
       0x7fedcb9a8765432101540,
       0x7fedcb9a8675432011580,
       0x6fedcba98765432101830,
       0x5fedcba98765432102830,
       0x4fedcba98765432102842,
       0x3fedcba98765432102844,
       0x3fedcba98765423102848,
       0x4fedcba98675432012881,
       0x3fedcba98675432012884,
       0x3fedcba98675423012888,
       0x2fedcba98765432102a40,
       0x2fedcba98675432012a80,
       0x2fedcb9a8765432102c40,
       0x2fedcb9a8675432012c80,
       0x23fedcba98675432014242,
       0x23fedcba98765432104281,
       0x23fedcb9a8675432014442,
       0x23fedcb9a8765432104481,
       0x1fedcba98765432105240,
       0x1fedcba98675432015280,
       0x1fedcb9a8765432105440,
       0x1fedcb9a8675432015480,
       0xfedcb9a8764532101330,
       0xfedcba98764532101530] (by decide +kernel)
  · exact via ⟨0,7,[3,4,0,0,0,2,5,2,2,2,1,1,2,2,0,0]⟩
      [] (by decide +kernel)
  · exact via ⟨0,5,[2,1,0,0,0,0,2,1,1,1,1,3,2,1,1,2]⟩
      [] (by decide +kernel)
  · exact via ⟨0,4,[0,0,0,0,2,2,2,2,0,0,0,2,2,0,0,2]⟩
      [] (by decide +kernel)
  · exact via ⟨0,6,[0,2,0,0,1,1,2,4,0,2,0,2,2,2,2,2]⟩
      [] (by decide +kernel)
  · exact via ⟨1,1,[0,0,0,0,0,0,6,6,0,0,0,6,0,0,0,6]⟩
      [0x2fedcba98765432101380,
       0x2fedcb9a8765432101580,
       0x1fedcba98765432101830,
       0x2dfedcba98765431201844,
       0x2dfedcba98765413201848,
       0x8fedcba98675430211884,
       0x8fedcba98675403211888,
       0x2fecdba98675432012340,
       0x2fecdb9a8675432012540,
       0x1fecdba98675432012830,
       0x8fecdba98765430122844,
       0x8fecdba98765403122848,
       0x2dfecdba98675431022884,
       0x2dfecdba98675413022888,
       0x29fecdba98675432014242,
       0x29fedcba98765432104281,
       0x29fecdb9a8675432014442,
       0x29fedcb9a8765432104481,
       0xfedcba98765432105280,
       0xfedcb9a8765432105480,
       0xfecdba98675432016240,
       0xfecdb9a8675432016440] (by decide +kernel)
  · exact via ⟨0,8,[2,2,0,0,1,1,6,2,2,4,0,2,4,0,2,2]⟩
      [] (by decide +kernel)
  · exact via ⟨0,8,[0,0,0,0,1,1,2,2,2,2,2,4,2,2,4,6]⟩
      [] (by decide +kernel)
  · exact via ⟨0,6,[2,1,0,0,1,1,4,2,1,1,1,2,3,0,1,2]⟩
      [] (by decide +kernel)
  · exact via ⟨0,6,[2,2,0,0,1,1,4,2,0,2,0,2,2,0,2,2]⟩
      [] (by decide +kernel)
  · exact via ⟨0,8,[0,0,0,0,1,1,2,2,2,2,2,4,2,2,4,6]⟩
      [] (by decide +kernel)
  · exact via ⟨0,8,[2,4,0,0,1,1,6,2,0,2,0,4,2,2,2,2]⟩
      [] (by decide +kernel)
  · exact via ⟨0,7,[2,0,2,0,0,0,4,0,2,1,1,5,2,2,2,3]⟩
      [] (by decide +kernel)
  · exact via ⟨0,7,[2,0,0,0,0,0,2,2,2,3,1,5,2,2,2,3]⟩
      [] (by decide +kernel)
  · exact via ⟨0,5,[1,1,0,0,1,1,3,2,0,1,1,2,1,1,1,2]⟩
      [] (by decide +kernel)
  · exact via ⟨1,1,[2,2,0,0,0,2,2,0,0,2,2,2,2,2,0,2]⟩
      [] (by decide +kernel)
  · exact via ⟨1,1,[0,0,0,0,0,0,6,0,0,6,0,0,6,0,0,0]⟩
      [0xfedcba98764532102832,
       0xfba9edc8764532014431] (by decide +kernel)
  · exact via ⟨5,5,[6,6,0,0,0,0,18,6,0,12,6,12,12,6,12,18]⟩
      [0xafedcba98765432101340,
       0x9fedcba98765432101380,
       0x8fedcba98765432101540,
       0x1b6c2ba1d07f5439e81844,
       0x1b6c2ba1d07f5493e81848,
       0x34fedcba98675432011882,
       0x7fedcba98765432101a80,
       0x8fba9edc8765432012340,
       0x6fedcba98765432102540,
       0x1d6c98a1d07f5432eb2841,
       0x5fedcba98765432102842,
       0x4fedcba98765432102844,
       0x4fedcba98765423102848,
       0x35fecdba98675432012882,
       0x3fedcba98765432102a80,
       0x2fedcba98765432102c40,
       0x1b6a1dc2b07f54398e4244,
       0x1b6a1dc2b07f54938e4248,
       0x34fba9edc8675432104281,
       0x5fba9edc8765432014441,
       0x1d6a1dc9807f5432be4442,
       0x4fba9edc8765432014444,
       0x4fba9edc8765423014448,
       0x35fba9ecd8675432104481,
       0x7fba9edc8765432015280,
       0x3fba9edc8765432015480,
       0x2fba9edc8765432016440,
       0xfba9edc8764532011330,
       0x1fedcba98764532102832,
       0x1fba9edc8764532014431] (by decide +kernel)
  · exact via ⟨0,5,[1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]⟩
      [0x24fedcba98765432100158,
       0x25fedcba98765432100258,
       0x26fedcba98765432100344,
       0x27fedcba98765432100522,
       0x28fedcba98765432100524,
       0x29fedcba98765432100544,
       0x2afedcba98765432100582,
       0x2bfedcba98765432100584,
       0x2cfedcba98765432100622,
       0x2dfedcba98765432100642,
       0x2efedcba98765432100644,
       0x2ffedcba98765432100682,
       0x27fedcab98765432100922,
       0x28fedcab98765432100924,
       0x29fedcab98765432100944,
       0x2afedcab98765432100982,
       0x2bfedcab98765432100984,
       0x2cfedcab98765432100a22,
       0x2dfedcab98765432100a42,
       0x2efedcab98765432100a44,
       0x2ffedcab98765432100a82,
       0x30fedcba98765432100c22,
       0x31fedcba98765432101144,
       0x32fedcba98765432101242,
       0x33fedcba98765432101244,
       0x34fedcba98765432101422,
       0x373210dca98eb5467f1424,
       0x34fedcab98765432101822,
       0x373210cda98eb5467f1824,
       0x1a3210a9dc8be5476f2142,
       0x113210a9dc8be5476f2144,
       0x10fedcba98765432102242,
       0xc3210a9dc8be5476f2244,
       0x3201dca98eb5476f2422,
       0x3201cda98eb5476f2822,
       0x1a3120a9dc8be5476f4142,
       0x113120a9dc8be5476f4144,
       0x10fdecba98765432104242,
       0xc3120a9dc8be5476f4244,
       0x3021dca98eb5476f4422,
       0x3021cda98eb5476f4822,
       0x1a1320a9dc8be5476f8142,
       0x111320a9dc8be5476f8144,
       0x10dfecba98765432108242,
       0xc1320a9dc8be5476f8244,
       0x321dca98eb5476f8422,
       0x321cda98eb5476f8822] (by decide +kernel)
  · exact via ⟨0,5,[1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]⟩
      [0x21fedcba98765432100158,
       0x21fedcba89765432100258,
       0x22fedcba98765432100342,
       0x22fedcba98765431200344,
       0x21fedc98ba756432100438,
       0x23fedcba98765432100522,
       0x23fedcba98765431200524,
       0x23fedc98ba756432100542,
       0x23fedc98ba756431200544,
       0x24fedcba98765432100582,
       0x24fedcba98765431200584,
       0x23fedcba89765432100622,
       0x23fedcba89765431200624,
       0x23fedc98ab756432100642,
       0x23fedc98ab756431200644,
       0x24fedcba89765432100682,
       0x24fedcba89765431200684,
       0x21fedc89ba756432100838,
       0x23fedcab98765432100922,
       0x23fedcab98765431200924,
       0x23fedc89ba756432100942,
       0x23fedc89ba756431200944,
       0x24fedcab98765432100982,
       0x24fedcab98765431200984,
       0x23fedcab89765432100a22,
       0x23fedcab89765431200a24,
       0x23fedc89ab756432100a42,
       0x23fedc89ab756431200a44,
       0x24fedcab89765432100a82,
       0x24fedcab89765431200a84,
       0x22fedc98ba756432100c22,
       0x22fedc98ba756431200c24,
       0xfedcba98765432101142,
       0xfedcba98765431201144,
       0xfedcba89765432101242,
       0xfedcba89765431201244,
       0xfedc98ba756432101422,
       0xfedc98ba756431201424,
       0xfedc89ba756432101822,
       0xfedc89ba756431201824,
       0xfecdba98765432102142,
       0xfecdba98765431202144,
       0xfecdba89765432102242,
       0xfecdba89765431202244,
       0xfecd98ba756432102422,
       0xfecd98ba756431202424,
       0xfecd89ba756432102822,
       0xfecd89ba756431202824,
       0xfcedba98765432104142,
       0xfcedba98765431204144,
       0xfcedba89765432104242,
       0xfcedba89765431204244,
       0xfced98ba756432104422,
       0xfced98ba756431204424,
       0xfced89ba756432104822,
       0xfced89ba756431204824,
       0xcfedba98765432108142,
       0xcfedba98765431208144,
       0xcfedba89765432108242,
       0xcfedba89765431208244,
       0xcfed98ba756432108422,
       0xcfed98ba756431208424,
       0xcfed89ba756432108822,
       0xcfed89ba756431208824] (by decide +kernel)
  · exact via ⟨0,6,[5,2,2,1,1,2,2,1,2,1,2,1,1,0,0,0]⟩
      [] (by decide +kernel)
  · exact via ⟨0,7,[3,2,2,1,1,2,2,1,2,1,2,1,1,1,1,1]⟩
      [] (by decide +kernel)
  · exact via ⟨0,0,[]⟩
      [0xfedcba98765432100000] (by decide +kernel)

theorem merge0512
    (h0096 : Frontier rows0096)
    (h0160 : Frontier rows0160)
    (h0192 : Frontier rows0192)
    (h0448 : Frontier rows0448)
    (h0480 : Frontier rows0480) : Frontier rows0512 := by
  refine extend ?_ links0512
  unfold ext0512
  refine put (fetch h0096 3 rfl) ?_
  refine put (fetch h0160 17 rfl) ?_
  refine put (fetch h0160 19 rfl) ?_
  refine put (fetch h0192 8 rfl) ?_
  refine put (fetch h0192 17 rfl) ?_
  refine put (fetch h0448 24 rfl) ?_
  refine put (fetch h0448 25 rfl) ?_
  refine put (fetch h0448 26 rfl) ?_
  refine put (fetch h0448 27 rfl) ?_
  refine put (fetch h0448 28 rfl) ?_
  refine put (fetch h0448 29 rfl) ?_
  refine put (fetch h0448 30 rfl) ?_
  refine put (fetch h0448 31 rfl) ?_
  refine put (fetch h0480 0 rfl) ?_
  refine put (fetch h0480 1 rfl) ?_
  refine put (fetch h0480 2 rfl) ?_
  refine put (fetch h0480 3 rfl) ?_
  refine put (fetch h0480 4 rfl) ?_
  refine put (fetch h0480 5 rfl) ?_
  refine put (fetch h0480 6 rfl) ?_
  refine put (fetch h0480 7 rfl) ?_
  refine put (fetch h0480 8 rfl) ?_
  refine put (fetch h0480 9 rfl) ?_
  refine put (fetch h0480 10 rfl) ?_
  refine put (fetch h0480 11 rfl) ?_
  refine put (fetch h0480 12 rfl) ?_
  refine put (fetch h0480 15 rfl) ?_
  refine put (fetch h0480 19 rfl) ?_
  refine put (fetch h0480 25 rfl) ?_
  refine put (fetch h0480 26 rfl) ?_
  refine put (fetch h0480 27 rfl) ?_
  refine put (fetch h0480 28 rfl) ?_
  refine put (fetch h0480 29 rfl) ?_
  refine put (fetch h0480 30 rfl) ?_
  refine put (fetch h0480 31 rfl) ?_
  exact noItems

end Eight.Table
