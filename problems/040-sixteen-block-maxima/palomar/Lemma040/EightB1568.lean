module

public import Lemma040.EightTable

@[expose] public section

namespace Eight.Table
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 12000000

def ext1568 : List Pos := [⟨15,[32976,32992,51456,36352,61440,6209,6274,10308]⟩,
  ⟨5,[32872,32880,35200,36352,61440,6177,10274,18497]⟩,
  ⟨5,[32872,32880,35200,36352,61440,6177,10274,6212]⟩,
  ⟨15,[32872,32880,35200,36352,61440,6177,6210,26656]⟩,
  ⟨15,[32872,32880,35200,36352,61440,6177,10274,6168]⟩,
  ⟨15,[32872,32880,35200,36352,61440,6177,10274,18624]⟩,
  ⟨15,[32872,32880,35200,36352,61440,6177,10274,22592]⟩,
  ⟨9,[15,51,197,337,3585,12801,50177]⟩,
  ⟨9,[15,51,197,785,3137,12545,50177]⟩,
  ⟨15,[33064,34864,33216,36352,61440,6401,8976,10498]⟩,
  ⟨15,[15,51,197,1793,6401,308]⟩,
  ⟨15,[15,51,197,1793,6401,338]⟩,
  ⟨15,[15,51,197,1793,6401,344,2580]⟩,
  ⟨15,[15,51,197,1793,6401,344,8468]⟩,
  ⟨15,[33352,32880,33664,52224,61440,16577,16664,5440]⟩,
  ⟨15,[33352,32880,33664,52224,61440,16577,16664,16706]⟩,
  ⟨15,[33352,32880,33664,52224,61440,16577,16664,16914]⟩,
  ⟨15,[33352,32880,33664,52224,61440,16577,16664,16930]⟩,
  ⟨5,[33352,32880,33664,52224,61440,16577,16664]⟩,
  ⟨5,[15,51,197,1793,6401,344]⟩,
  ⟨15,[15,51,197,1793,6401,788]⟩,
  ⟨15,[15,51,197,1793,6401,2580,308]⟩,
  ⟨15,[15,51,197,1793,6401,2580,338]⟩,
  ⟨15,[15,51,197,1793,6401,2580,340]⟩,
  ⟨15,[15,51,197,1793,6401,2580,356]⟩,
  ⟨15,[15,51,197,1793,6401,2580,804]⟩,
  ⟨15,[15,51,197,1793,6401,2580,834]⟩,
  ⟨15,[15,51,197,1793,6401,2580,1300]⟩,
  ⟨15,[15,51,197,1793,6401,2580,1316]⟩,
  ⟨15,[15,51,197,1793,6401,2580,2596]⟩,
  ⟨15,[15,51,197,1793,6401,2580,2626]⟩,
  ⟨15,[15,51,197,1793,6401,2580,3092]⟩,
  ⟨15,[15,51,197,1793,6401,2580,3108]⟩]

theorem links1568 : Linked ext1568 rows1568 := by
  unfold rows1568
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, True.intro⟩
  · exact via ⟨0,6,[4,2,2,1,1,1,1,1,3,1,1,2,2,0,0,0]⟩
      [] (by decide +kernel)
  · exact via ⟨0,6,[4,3,2,1,2,2,1,1,2,1,1,1,1,0,0,0]⟩
      [] (by decide +kernel)
  · exact via ⟨0,5,[3,2,2,1,1,1,1,1,2,1,1,1,1,0,0,0]⟩
      [] (by decide +kernel)
  · exact via ⟨0,6,[4,0,2,0,2,0,0,0,4,2,2,2,2,2,0,0]⟩
      [] (by decide +kernel)
  · exact via ⟨0,5,[1,0,0,1,1,1,3,2,1,1,1,1,2,0,1,2]⟩
      [] (by decide +kernel)
  · exact via ⟨0,5,[1,0,0,1,1,1,3,1,2,1,1,1,2,0,1,2]⟩
      [] (by decide +kernel)
  · exact via ⟨0,5,[1,0,0,1,1,1,3,2,1,1,1,1,1,1,1,2]⟩
      [] (by decide +kernel)
  · exact via ⟨0,5,[1,0,0,1,1,1,3,1,2,1,1,1,1,1,1,2]⟩
      [] (by decide +kernel)
  · exact via ⟨0,7,[2,1,0,2,1,1,5,2,2,2,1,0,1,0,3,3]⟩
      [] (by decide +kernel)
  · exact via ⟨0,6,[1,0,0,2,1,1,4,1,2,2,2,0,2,0,1,3]⟩
      [] (by decide +kernel)
  · exact via ⟨0,5,[1,0,0,2,1,1,3,1,1,2,1,0,1,0,1,3]⟩
      [] (by decide +kernel)
  · exact via ⟨1,1,[2,0,0,0,0,0,0,2,2,0,2,2,2,2,4,2]⟩
      [0x6fedcba987654321018c0,
       0x5fedcba98765432101940,
       0x6febadc987654321024c0,
       0x5febadc98765432102540,
       0x4fedcba987654321028c0,
       0x3fedcba98765432102940,
       0x10b51d0c7e6fa9824340c2,
       0x10b51d0c7e6fa9842340c4,
       0x19fedcba98765432104118,
       0x19fedcba98764532104128,
       0x2fedcba98765432104142,
       0x2fedcba98765431204144,
       0x1fedcba98765432104310,
       0x1fedcba98764532104320,
       0xfedcba98765432104610,
       0xfedcba98764532104620,
       0xfebadc98765432105210,
       0xfebadc98764532105220] (by decide +kernel)
  · exact via ⟨0,5,[1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]⟩
      [0x21fedcba98765432100134,
       0x22fedcba98765432100152,
       0x23fedcba98765432100154,
       0x18fedcba98765432100158,
       0x24fedcba98765432100164,
       0x22fedcba98675432100192,
       0x23fedcba98675432100194,
       0x18fedcba98675432100198,
       0x24fedcba986754321001a4,
       0x25fedcba98765432100324,
       0x26fedcba98765432100342,
       0x26fedcba98675432100382,
       0x27fedcba98765432100514,
       0x28fedcba98765432100524,
       0x25feda9cb8765432100924,
       0x26feda9cb8765432100942,
       0x26feda9cb8675432100982,
       0x29fedcba98765432100a24,
       0x2afedcba98765432100a42,
       0x2afedcba98675432100a82,
       0x2bfedcba98765432100c14,
       0x2cfedcba98765432100c24,
       0xbfedcba98765432100c42,
       0xbfedcba98675432100c82,
       0x27feda9cb8765432101114,
       0x28feda9cb8765432101124,
       0x2bfeda9cb8765432101214,
       0x2cfeda9cb8765432101224,
       0xbfeda9cb8765432101242,
       0xbfeda9cb8675432101282,
       0xafedcba98765432101414,
       0x9fedcba98765432101424,
       0x8fedcba98765432102114,
       0x210dcbae5478369f2124,
       0x8fdecba98765432104114,
       0x201dcbae5478369f4124,
       0x8dfecba98765432108114,
       0x21dcbae5478369f8124] (by decide +kernel)
  · exact via ⟨0,7,[5,3,3,1,2,2,2,2,2,1,1,1,1,0,0,0]⟩
      [] (by decide +kernel)
  · exact via ⟨0,7,[5,3,3,1,2,2,2,2,2,1,1,1,1,0,0,0]⟩
      [] (by decide +kernel)
  · exact via ⟨0,7,[5,3,3,1,2,2,2,2,2,1,1,1,1,0,0,0]⟩
      [] (by decide +kernel)
  · exact via ⟨0,6,[4,2,3,1,1,1,2,2,2,1,1,1,1,0,0,0]⟩
      [] (by decide +kernel)
  · exact via ⟨0,7,[5,3,2,1,2,2,1,1,3,2,2,1,1,0,0,0]⟩
      [] (by decide +kernel)
  · exact via ⟨0,7,[5,2,3,1,1,1,2,2,3,2,2,1,1,0,0,0]⟩
      [] (by decide +kernel)
  · exact via ⟨0,7,[3,2,5,2,2,2,1,1,4,0,0,0,0,4,0,0]⟩
      [] (by decide +kernel)
  · exact via ⟨0,6,[4,4,2,2,2,2,2,0,2,0,0,0,0,2,0,0]⟩
      [] (by decide +kernel)
  · exact via ⟨1,1,[0,0,0,0,0,0,6,6,0,0,0,0,0,0,6,6]⟩
      [0x1ab51d0c7e6fa982431540,
       0x1ab51dc07e6fa982431940,
       0x1ab5d10c7e6fa982432540,
       0x1ab5d1c07e6fa982432940,
       0x16bfa9870e651dc2434118,
       0x16bfa9870e65d1c2434128,
       0x17bfa987c2651d0e434214,
       0x17bfa987c265d10e434224,
       0x18bfa987c165ed02434230,
       0x1bbfa987ce651d02434310,
       0x1bbfa987ce65d102434320,
       0x15bfa98ec1762d03544610,
       0x15bfa98ec176d203544620,
       0x15bfa9e8c1762d03544a10,
       0x15bfa9e8c176d203544a20,
       0x15bf8ea9c1762d03545210,
       0x15bf8ea9c176d203545220,
       0x15bfe8a9c1762d03546210,
       0x15bfe8a9c176d203546220] (by decide +kernel)
  · exact via ⟨0,7,[3,2,5,2,2,2,1,1,4,0,0,0,0,2,2,0]⟩
      [] (by decide +kernel)
  · exact via ⟨0,6,[0,2,0,2,4,2,2,2,0,2,0,0,0,0,4,2]⟩
      [] (by decide +kernel)
  · exact via ⟨0,7,[2,0,2,2,1,1,5,2,2,2,0,0,0,0,4,3]⟩
      [] (by decide +kernel)
  · exact via ⟨0,7,[2,0,0,2,1,3,5,2,2,2,0,0,0,0,4,3]⟩
      [] (by decide +kernel)
  · exact via ⟨2,2,[3,3,0,0,3,3,0,3,3,0,3,3,3,3,6,3]⟩
      [0x2fedcba98765432104098,
       0x2afedcba654987320140a8,
       0x1cbfa987c2651d04e340c4,
       0x2afedcba98765432104118,
       0x2bfedcba98764532104128,
       0x1ebfa987c4351d02e64141,
       0x29efdcba83460712954142,
       0x1fedcba98765432104144,
       0xfedcba98765432104160,
       0x1cbfa98751dc26043e4214,
       0x29efdcba60783412594221,
       0x1ebfa98751dc43026e4222,
       0x1fedcba65498732014224,
       0xfedcba65498732014320,
       0x238f7635d49b0c12ea4540,
       0x238f7635b0cd4912ae4620,
       0x238f7653d49b0c12ea4940,
       0x238f7653b0cd4912ae4a20,
       0x238f3576d49b0c12ea5140,
       0x238f3576b0cd4912ae5220,
       0x238f5376d49b0c12ea6140,
       0x238f5376b0cd4912ae6220] (by decide +kernel)
  · exact via ⟨0,5,[1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]⟩
      [0xdfedcba98765432100152,
       0x28fedcba98765432100158,
       0xcfedcba98765432100162,
       0xbfedcba98765432100164,
       0x2d210dcbae5487369f0168,
       0xdfedcba98675432100192,
       0x28fedcba98675432100198,
       0xcfedcba986754321001a2,
       0xbfedcba986754321001a4,
       0x2d210dcbae4587369f01a8,
       0xafedcba987654321001c2,
       0x9fedcba98765432100324,
       0x8fedcba98765432100342,
       0x8fedcba98675432100382,
       0x9fedcb9a8765432100524,
       0x8fedcb9a8765432100542,
       0x8fedcb9a8675432100582,
       0x9feda9cb8765432100924,
       0x8feda9cb8765432100942,
       0x8feda9cb8675432100982,
       0x17fedcba98765432100a14,
       0xf210dcbae5487369f0a24,
       0x17fedcb9a8765432100c14,
       0xf210dcabe5487369f0c24,
       0x9fed9acb8765432101124,
       0x8fed9acb8765432101142,
       0x8fed9acb8675432101182,
       0x17fedbca98765432101214,
       0xf210cdbae5487369f1224,
       0x17fedbc9a8765432101414,
       0xf210cdabe5487369f1424,
       0x7fedcba98765432102124,
       0x6fedcba98765432102142,
       0x6fedcba98675432102182,
       0x5210dcbae5487369f4114,
       0x4fedcba98765432104124,
       0x201dcbae8754396f4142,
       0x201dcbae7854396f4182,
       0x5120dcbae5487369f8114,
       0x4efdcba98765432108124,
       0x21dcbae8754396f8142,
       0x21dcbae7854396f8182] (by decide +kernel)
  · exact via ⟨0,5,[1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]⟩
      [0x26fedcba98765432100134,
       0x27fedcba98765432100152,
       0x27fedcba98547631200154,
       0x2ffedcba98765432100158,
       0x27fedcba98764532100162,
       0x27fedcba98546731200164,
       0x2ffedcba98764532100168,
       0x27fedcba98675432100192,
       0x27fedcba98457631200194,
       0x2ffedcba98675432100198,
       0x27fedcba986745321001a2,
       0x27fedcba984567312001a4,
       0x2ffedcba986745321001a8,
       0x26fedcba985476312001c2,
       0x30fedcba98765432100314,
       0x30fedcba98764532100324,
       0x30fedcba98547631200342,
       0x30fedcba98457631200382,
       0x30fedcb9a8765432100514,
       0x30fedcb9a8764532100524,
       0x30fedcb9a8547631200542,
       0x30fedcb9a8457631200582,
       0x30feda9cb8765432100914,
       0x30feda9cb8764532100924,
       0x30feda9cb8547631200942,
       0x30feda9cb8457631200982,
       0xffedcba98765432100a14,
       0xffedcba98764532100a24,
       0xffedcba98547631200a42,
       0xffedcba98457631200a82,
       0xffedcb9a8765432100c14,
       0xffedcb9a8764532100c24,
       0xffedcb9a8547631200c42,
       0xffedcb9a8457631200c82,
       0x30fed9acb8765432101114,
       0x30fed9acb8764532101124,
       0x30fed9acb8547631201142,
       0x30fed9acb8457631201182,
       0xffedbca98765432101214,
       0xffedbca98764532101224,
       0xffedbca98547631201242,
       0xffedbca98457631201282,
       0xffedbc9a8765432101414,
       0xffedbc9a8764532101424,
       0xffedbc9a8547631201442,
       0xffedbc9a8457631201482,
       0xfedcba98765432102114,
       0xfedcba98764532102124,
       0xfedcba98547631202142,
       0xfedcba98457631202182,
       0xfdecba98765432104114,
       0xfdecba98764532104124,
       0xfdecba98547631204142,
       0xfdecba98457631204182,
       0xdfecba98765432108114,
       0xdfecba98764532108124,
       0xdfecba98547631208142,
       0xdfecba98457631208182] (by decide +kernel)
  · exact via ⟨0,6,[3,2,2,1,1,1,1,1,2,2,1,1,1,1,1,0]⟩
      [] (by decide +kernel)
  · exact via ⟨0,0,[]⟩
      [0xfedcba98765432100000,
       0x258fedcba9765432108051,
       0x258fedcba9764532108061,
       0x258fedcba9675432108091,
       0x258fedcba96745321080a1,
       0x263fe72ba6dc5198408811,
       0x263fe72ba6dc1598408821,
       0x263fe72ba651dc94808841,
       0x263fe72ba615dc94808881,
       0x263fe27ba6dc5198409011,
       0x263fe27ba6dc1598409021,
       0x263fe27ba651dc94809041,
       0x263fe27ba615dc94809081,
       0x26372feb6adc519840a011,
       0x26372feb6adc159840a021,
       0x26372feb6a51dc9480a041,
       0x26372feb6a15dc9480a081,
       0x2587654321fedcba90a801,
       0x2587645321fedcba90b001,
       0x26327feb6adc519840c011,
       0x26327feb6adc159840c021,
       0x26327feb6a51dc9480c041,
       0x26327feb6a15dc9480c081,
       0x2586754321fedcba90c801,
       0x2586745321fedcba90d001] (by decide +kernel)
  · exact via ⟨0,6,[2,2,2,1,1,1,1,1,2,1,1,1,1,1,1,1]⟩
      [] (by decide +kernel)

theorem merge1568
    (h0512 : Frontier rows0512)
    (h0672 : Frontier rows0672)
    (h1056 : Frontier rows1056)
    (h1280 : Frontier rows1280)
    (h1344 : Frontier rows1344)
    (h1504 : Frontier rows1504)
    (h1536 : Frontier rows1536) : Frontier rows1568 := by
  refine extend ?_ links1568
  unfold ext1568
  refine put (fetch h0512 5 rfl) ?_
  refine put (fetch h0672 7 rfl) ?_
  refine put (fetch h0672 16 rfl) ?_
  refine put (fetch h0672 18 rfl) ?_
  refine put (fetch h0672 21 rfl) ?_
  refine put (fetch h0672 26 rfl) ?_
  refine put (fetch h0672 27 rfl) ?_
  refine put (fetch h1056 7 rfl) ?_
  refine put (fetch h1280 18 rfl) ?_
  refine put (fetch h1344 2 rfl) ?_
  refine put (fetch h1504 26 rfl) ?_
  refine put (fetch h1504 27 rfl) ?_
  refine put (fetch h1536 4 rfl) ?_
  refine put (fetch h1536 5 rfl) ?_
  refine put (fetch h1536 6 rfl) ?_
  refine put (fetch h1536 8 rfl) ?_
  refine put (fetch h1536 9 rfl) ?_
  refine put (fetch h1536 11 rfl) ?_
  refine put (fetch h1536 17 rfl) ?_
  refine put (fetch h1536 18 rfl) ?_
  refine put (fetch h1536 19 rfl) ?_
  refine put (fetch h1536 20 rfl) ?_
  refine put (fetch h1536 21 rfl) ?_
  refine put (fetch h1536 22 rfl) ?_
  refine put (fetch h1536 23 rfl) ?_
  refine put (fetch h1536 24 rfl) ?_
  refine put (fetch h1536 25 rfl) ?_
  refine put (fetch h1536 26 rfl) ?_
  refine put (fetch h1536 27 rfl) ?_
  refine put (fetch h1536 28 rfl) ?_
  refine put (fetch h1536 29 rfl) ?_
  refine put (fetch h1536 30 rfl) ?_
  refine put (fetch h1536 31 rfl) ?_
  exact noItems

end Eight.Table
