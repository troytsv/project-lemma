module

public import Lemma040.EightTable

@[expose] public section

namespace Eight.Table
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 12000000

def ext0128 : List Pos := [⟨15,[32976,32992,36096,36352,61440,5185,10305,17537,6274]⟩,
  ⟨5,[32976,32992,36096,36352,61440,5185,10305,17537]⟩,
  ⟨15,[32976,32992,36096,36352,61440,5185,10369,4992]⟩,
  ⟨15,[32976,32992,36096,36352,61440,5185,10369,5250]⟩,
  ⟨15,[32976,32992,36096,36352,61440,5185,9282,6274,17537]⟩,
  ⟨15,[32976,32992,36096,36352,61440,5185,9282,6274,17540]⟩,
  ⟨5,[32976,32992,36096,36352,61440,5185,9282,6274]⟩,
  ⟨15,[32976,32992,36096,36352,61440,5185,10369,17473]⟩,
  ⟨5,[32976,32992,36096,36352,61440,5185,5186,10308,17540,6280]⟩,
  ⟨5,[32976,32992,36096,36352,61440,5185,5186,10308,17540]⟩,
  ⟨15,[32976,32992,36096,36352,61440,5185,10306,17538,6273]⟩,
  ⟨5,[32976,32992,36096,36352,61440,5185,10306,9348,18561]⟩]

theorem links0128 : Linked ext0128 rows0128 := by
  unfold rows0128
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, True.intro⟩
  · exact via ⟨0,4,[0,0,0,0,2,2,2,2,0,0,2,0,0,2,0,2]⟩
      [] (by decide +kernel)
  · exact via ⟨0,6,[1,1,2,0,0,0,3,1,1,1,4,2,1,2,1,2]⟩
      [] (by decide +kernel)
  · exact via ⟨0,6,[2,2,0,0,1,1,4,2,0,0,2,2,2,2,0,2]⟩
      [] (by decide +kernel)
  · exact via ⟨0,6,[2,2,0,0,1,1,4,2,0,0,2,2,2,2,0,2]⟩
      [] (by decide +kernel)
  · exact via ⟨21,21,[31,33,35,27,0,25,2,0,0,60,31,35,29,35,37,0]⟩
      [] (by decide +kernel)
  · exact via ⟨1,1,[2,2,1,1,0,1,0,0,0,3,2,2,1,1,2,0]⟩
      [] (by decide +kernel)
  · exact via ⟨5,5,[9,7,7,7,0,7,0,0,0,12,7,7,9,9,9,0]⟩
      [0xfedcba89764532104342,
       0x1fedcba89764532104344,
       0x1fedcba89764523104348] (by decide +kernel)
  · exact via ⟨3,3,[4,5,5,4,0,3,0,0,0,8,5,4,5,5,6,0]⟩
      [0xfdec7645ba8932102381,
       0xfedcba89764532104831] (by decide +kernel)
  · exact via ⟨3,3,[5,5,4,4,0,3,1,0,0,7,5,4,6,5,5,0]⟩
      [0x11fedcba98765431201444,
       0x11fedcba98765413201448,
       0x12fedcba98765432101881,
       0x8fedc6754ab9832011882,
       0x13fecdab98765432011884,
       0x13fecdab98765423011888,
       0x7fedcba98765432102430,
       0x6fedcba98765432102444,
       0x6fedcba98765423102448,
       0xcfdceba98675432102481,
       0xdfdceba98675430122484,
       0xdfdceba98675403122488,
       0x5fedcba98765432102881,
       0x4fedcba98765432103880,
       0x7fdec7654ba9832104340,
       0x6fdec7654ba9832104444,
       0x6fdec7654ba9823104448,
       0xcfcde6754ba9832104841,
       0xdfcde6754ba9830124844,
       0xdfcde6754ba9803124848,
       0x5fdec7654ba9832104881,
       0x4fdec7654ba9832105880,
       0x1fdec7645ba8932102381,
       0xfdec7645ba8932102434,
       0xfdec7645ba8923102438,
       0xfedcba89764532104344,
       0xfedcba89764523104348,
       0x1fedcba89764532104831] (by decide +kernel)
  · exact via ⟨0,5,[1,0,0,0,1,1,2,3,0,0,2,1,2,1,2,2]⟩
      [] (by decide +kernel)
  · exact via ⟨0,6,[2,0,0,0,1,1,2,4,0,0,0,4,2,2,2,2]⟩
      [] (by decide +kernel)
  · exact via ⟨7,7,[6,12,12,0,0,0,18,12,0,0,18,12,18,24,0,12]⟩
      [] (by decide +kernel)
  · exact via ⟨1,1,[2,4,0,0,0,0,2,0,0,0,2,0,2,4,0,0]⟩
      [] (by decide +kernel)
  · exact via ⟨7,7,[12,6,0,0,0,0,6,12,0,0,18,18,24,24,12,24]⟩
      [0xfedcba89764532102342,
       0x1fedcba89764532102344,
       0x1fedcba89764523102348] (by decide +kernel)
  · exact via ⟨1,1,[2,0,0,0,0,0,2,2,0,0,2,2,2,2,2,4]⟩
      [0x10fedcba98765432101380,
       0x11fedcba98765432101482,
       0x11fedcba98765431201484,
       0x11fedcba98765413201488,
       0x10fedc7654ba9832101830,
       0x11fedc7654ba9832101842,
       0x11fedc7654ba9831201844,
       0x11fedc7654ba9813201848,
       0x14fedcab98675432011882,
       0x14fedcab98675430211884,
       0x14fedcab98675403211888,
       0x10fecdab98675432102340,
       0x10fecd6754ab9832102430,
       0x14fecdba98765432012442,
       0x14fecdba98765430212444,
       0x14fecdba98765403212448,
       0x11fecd6754ab9832102482,
       0x11fecd6754ab9831202484,
       0x11fecd6754ab9813202488,
       0x11fecdab98675432102842,
       0x11fecdab98675431202844,
       0x11fecdab98675413202848,
       0x15fedcba98765432104441,
       0xffced7654ab9832104481,
       0x5fced7654ab9832014482,
       0x5fced7654ab9830214484,
       0x5fced7654ab9803214488,
       0xffcedab98765432104841,
       0x5fcedab98765432014842,
       0x5fcedab98765430214844,
       0x5fcedab98765403214848,
       0x15fecdab98675432104881,
       0x4fedcba98765432105480,
       0x4fedc7654ba9832105840,
       0x3fedcba98765432105880,
       0x3fecdab98675432106440,
       0x4fecd6754ab9832106480,
       0x4fecdab98675432106840,
       0xfecd6745ab8932101382,
       0xfecd6745ab8931201384,
       0xfecd6745ab8913201388,
       0xfecdab89674532101832,
       0xfecdab89674531201834,
       0xfecdab89674513201838,
       0xfedc7645ba8932102342,
       0xfedc7645ba8931202344,
       0xfedc7645ba8913202348,
       0xfedcba89764532102432,
       0xfedcba89764531202434,
       0xfedcba89764513202438] (by decide +kernel)
  · exact via ⟨0,4,[0,0,0,0,0,0,0,2,2,2,2,2,2,0,0,2]⟩
      [] (by decide +kernel)
  · exact via ⟨0,4,[0,0,0,0,0,0,0,2,2,2,2,2,2,0,0,2]⟩
      [] (by decide +kernel)
  · exact via ⟨0,6,[0,0,1,1,1,1,2,4,0,0,2,2,2,2,2,2]⟩
      [] (by decide +kernel)
  · exact via ⟨1,1,[0,3,0,3,0,3,0,0,0,3,0,0,0,1,1,0]⟩
      [0xfedcba98765432106480,
       0xfedcab98675410326840] (by decide +kernel)
  · exact via ⟨0,6,[1,1,2,0,0,0,2,2,1,1,4,2,2,2,0,2]⟩
      [] (by decide +kernel)
  · exact via ⟨0,4,[0,0,0,0,2,2,2,2,0,0,0,2,2,0,0,2]⟩
      [] (by decide +kernel)
  · exact via ⟨0,6,[1,1,2,0,1,1,4,2,0,0,2,2,2,2,0,2]⟩
      [] (by decide +kernel)
  · exact via ⟨0,6,[1,1,0,2,0,0,2,2,1,1,4,2,2,2,0,2]⟩
      [] (by decide +kernel)
  · exact via ⟨8,8,[0,17,13,18,0,17,0,9,0,17,0,9,9,13,13,0]⟩
      [0x2fedcba98765432101830,
       0x1fedcba98765432102484,
       0xfedcba98765432102488,
       0x1ffedcba98765432104484,
       0x162dbca107f543e986480] (by decide +kernel)
  · exact via ⟨0,6,[0,0,2,0,1,1,2,4,0,0,2,2,2,2,2,2]⟩
      [] (by decide +kernel)
  · exact via ⟨4,4,[0,11,9,4,0,6,0,2,0,6,0,2,12,9,9,0]⟩
      [0x8fedcba98765432101380,
       0x8fedc7654ba9832101830,
       0x6fedcba98765432101888,
       0x5fedcba98765432102484,
       0x1fedc7654ba9823102488,
       0x5fedc7654ba9832102844,
       0x1fedcba98765423102848,
       0x5fdecba98765432104484,
       0x1fdec7654ba9823104488,
       0x5fdec7654ba9832104844,
       0x1fdecba98765423104848,
       0xfedcba98765432106480,
       0xfedc7654ba9832106840] (by decide +kernel)
  · exact via ⟨0,4,[0,0,0,0,0,0,2,0,2,2,2,2,0,2,0,2]⟩
      [] (by decide +kernel)
  · exact via ⟨0,4,[0,0,0,0,2,2,2,2,0,0,0,2,2,0,0,2]⟩
      [] (by decide +kernel)
  · exact via ⟨0,4,[0,0,0,0,2,2,2,2,0,0,2,0,0,2,0,2]⟩
      [] (by decide +kernel)
  · exact via ⟨0,6,[1,1,2,0,1,1,4,2,0,0,2,2,2,2,0,2]⟩
      [] (by decide +kernel)
  · exact via ⟨1,1,[0,2,2,2,0,2,0,1,0,2,0,1,1,2,2,0]⟩
      [0x7fedc7654ba9823101884,
       0x7fedcba98765432101888,
       0x7a3d7c610bf982e545880] (by decide +kernel)
  · exact via ⟨0,6,[1,1,2,0,1,1,4,2,0,0,2,2,2,2,0,2]⟩
      [] (by decide +kernel)

theorem merge0128
    (h0096 : Frontier rows0096) : Frontier rows0128 := by
  refine extend ?_ links0128
  unfold ext0128
  refine put (fetch h0096 4 rfl) ?_
  refine put (fetch h0096 8 rfl) ?_
  refine put (fetch h0096 12 rfl) ?_
  refine put (fetch h0096 13 rfl) ?_
  refine put (fetch h0096 19 rfl) ?_
  refine put (fetch h0096 20 rfl) ?_
  refine put (fetch h0096 22 rfl) ?_
  refine put (fetch h0096 23 rfl) ?_
  refine put (fetch h0096 25 rfl) ?_
  refine put (fetch h0096 26 rfl) ?_
  refine put (fetch h0096 27 rfl) ?_
  refine put (fetch h0096 31 rfl) ?_
  exact noItems

end Eight.Table
