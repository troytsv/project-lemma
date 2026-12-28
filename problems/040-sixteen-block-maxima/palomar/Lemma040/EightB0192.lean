module

public import Lemma040.EightTable

@[expose] public section

namespace Eight.Table
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 12000000

def ext0192 : List Pos := [⟨15,[32976,32992,36096,36352,61440,5185,6273,9346]⟩,
  ⟨15,[32976,32992,36096,36352,61440,5185,10305,6210]⟩,
  ⟨15,[32976,32992,36096,36352,61440,5185,10305,6274]⟩,
  ⟨15,[32976,32992,36096,36352,61440,5185,10305,17474]⟩,
  ⟨15,[32976,32992,36096,36352,61440,5185,10369,5250]⟩,
  ⟨15,[32976,32992,36096,36352,61440,5185,9282,6274,9348]⟩,
  ⟨15,[32976,32992,36096,36352,61440,5185,9282,6274,17540]⟩,
  ⟨5,[32976,32992,36096,36352,61440,5185,9282,6274]⟩,
  ⟨5,[32976,32992,36096,36352,61440,5185,10306,9348,18561]⟩,
  ⟨15,[32976,32992,36096,36352,61440,5185,10306,17538,9284]⟩,
  ⟨5,[32976,32992,36096,36352,61440,5185,10306,17538]⟩,
  ⟨5,[32976,32992,36096,36352,61440,5185,5186,10308,6280]⟩,
  ⟨5,[32976,32992,36096,36352,61440,5185,5186,6276]⟩,
  ⟨15,[32976,32992,36096,36352,61440,5185,5186,9024]⟩,
  ⟨15,[32976,32992,36096,36352,61440,5185,5186,10308,9264]⟩,
  ⟨5,[32976,32992,36096,36352,61440,5185,5186,10308,9352]⟩,
  ⟨5,[32976,32992,36096,36352,61440,5185,5186,10308]⟩,
  ⟨15,[32976,32992,36096,36352,61440,5185,6210,5252,10369]⟩,
  ⟨5,[32976,32992,36096,36352,61440,5185,6210,5252]⟩,
  ⟨5,[32976,32992,36096,36352,61440,5185,9282,6212]⟩,
  ⟨15,[32976,32992,36096,36352,61440,5185,6274,4928]⟩,
  ⟨15,[32976,32992,36096,36352,61440,5185,10306,9348,6273]⟩,
  ⟨15,[32976,32992,36096,36352,61440,5185,10306,9348,6274]⟩,
  ⟨5,[32976,32992,36096,36352,61440,5185,10306,9348,6280]⟩,
  ⟨15,[32976,32992,36096,36352,61440,5185,10306,9348,9024]⟩,
  ⟨15,[32976,32992,36096,36352,61440,5185,10306,9348,17474]⟩,
  ⟨5,[32872,32880,35200,36352,61440,6177,6178,8864,10308]⟩,
  ⟨15,[32976,32992,36096,36352,61440,5185,10306,9348,22656]⟩]

theorem links0192 : Linked ext0192 rows0192 := by
  unfold rows0192
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, True.intro⟩
  · exact via ⟨9,9,[13,15,13,13,0,13,2,0,0,20,11,13,15,17,15,0]⟩
      [] (by decide +kernel)
  · exact via ⟨3,3,[5,5,5,3,0,3,0,0,0,8,5,5,5,5,5,0]⟩
      [0xfedcba89764532102438] (by decide +kernel)
  · exact via ⟨2,2,[3,3,3,3,0,2,0,0,0,5,3,3,4,4,3,0]⟩
      [0x11fedcba98765413201448,
       0x7fecdba98675430121482,
       0x7fecd6754ba9831021844,
       0x17fedcba98765432101881,
       0x18fedcba98765432101882,
       0x18fedc7654ba9831201884,
       0x19fedcba98765432101888,
       0x1afedcba98765432102340,
       0x1afedc7654ba9831202430,
       0xdfecd7654ab9810322488,
       0xdfecdab98765413022848,
       0x13fecd6754ab9832102881,
       0x10a5d4c610bf9832e74441,
       0x1bfedcba98765432104442,
       0x1bfedc7654ba9831204444,
       0x1c59d7cb106f43a2e84448,
       0x8fdceba98675430124482,
       0x8fdce6754ba9831024844,
       0xafedcba98765432104881,
       0x1dfedcba98765432105880,
       0xfedc7645ba8931204344,
       0xfedcba89764532104432] (by decide +kernel)
  · exact via ⟨0,6,[0,2,0,0,1,1,2,4,0,0,2,2,2,2,2,2]⟩
      [] (by decide +kernel)
  · exact via ⟨1,1,[0,0,0,0,0,6,0,0,0,6,0,0,6,0,0,0]⟩
      [] (by decide +kernel)
  · exact via ⟨1,1,[2,2,0,0,0,0,2,2,0,0,2,2,2,2,2,2]⟩
      [0xfedcba89764532101330] (by decide +kernel)
  · exact via ⟨1,1,[2,2,0,0,0,0,2,2,0,0,4,4,2,2,0,2]⟩
      [0x1fedcba89764532101330,
       0xfedcba89764532104381] (by decide +kernel)
  · exact via ⟨1,1,[0,0,0,0,0,0,3,3,0,0,3,3,3,0,0,6]⟩
      [0x1bfedcba98765432101340,
       0x1bfedcab98675432011380,
       0x1bfedc7654ba9832101430,
       0x13fedcba98765431201444,
       0x13fedcba98765413201448,
       0x19fedc7654ab9830211484,
       0x19fedc7654ab9803211488,
       0x1bfedc6754ab9832011830,
       0x19fedcab98765430211844,
       0x19fedcab98765403211848,
       0x13fedcab98675431021884,
       0x13fedcab98675413021888,
       0xefedcba98765432102442,
       0x9fedc7654ba9832102481,
       0x9fedcab98675432012482,
       0x4fecd7654ab9830212484,
       0x4fecd7654ab9803212488,
       0x9fedcba98765432102841,
       0x9fedc6754ab9832012842,
       0x4fecdab98765430212844,
       0x4fecdab98765403212848,
       0xefedcab98675432012881,
       0xefdecba98765432104442,
       0x9fdec7654ba9832104481,
       0x9fdecab98675432014482,
       0x4fced7654ab9830214484,
       0x4fced7654ab9803214488,
       0x9fdecba98765432104841,
       0x9fdec6754ab9832014842,
       0x4fcedab98765430214844,
       0x4fcedab98765403214848,
       0xefdecab98675432014881,
       0x3fedcba98765432106480,
       0x3fedc7654ba9832106840,
       0x2fedcba89764532101330,
       0xfedc6745ab8932012342,
       0xfedc7645ba8932102381,
       0xfedcab89674532012432,
       0xfedcba89764532102831,
       0xfdec6745ab8932014342,
       0xfdec7645ba8932104381,
       0xfdecab89674532014432,
       0xfdecba89764532104831] (by decide +kernel)
  · exact via ⟨0,4,[0,0,0,0,0,0,2,0,2,2,2,2,2,0,0,2]⟩
      [] (by decide +kernel)
  · exact via ⟨0,6,[0,0,0,0,1,1,2,2,1,1,2,2,2,2,2,4]⟩
      [] (by decide +kernel)
  · exact via ⟨0,4,[0,0,0,0,0,0,2,0,2,2,2,2,0,0,2,2]⟩
      [] (by decide +kernel)
  · exact via ⟨0,8,[2,2,2,0,1,1,6,2,0,0,6,0,2,2,2,2]⟩
      [] (by decide +kernel)
  · exact via ⟨0,6,[1,1,0,1,1,4,2,2,0,2,0,2,2,2,0,2]⟩
      [] (by decide +kernel)
  · exact via ⟨0,4,[0,0,0,2,2,2,2,0,0,0,0,2,0,2,0,2]⟩
      [] (by decide +kernel)
  · exact via ⟨0,6,[1,1,0,1,1,4,2,2,0,2,0,2,2,2,0,2]⟩
      [] (by decide +kernel)
  · exact via ⟨0,6,[1,1,0,0,0,2,2,1,1,1,1,4,2,2,2,2]⟩
      [] (by decide +kernel)
  · exact via ⟨2,2,[0,2,3,0,6,0,3,3,3,3,3,0,0,3,3,4]⟩
      [0x3fedcba987654321012c0,
       0x16a2e760c1dbf983541340,
       0x16a2e761d0cbf9835414c0,
       0x2fedcba98765432102818,
       0x2afedcba98765432102844,
       0x1fedcba987654321028c0,
       0x29a2d760c1ebf983542940,
       0x1fedcb87a965432102a40,
       0x29a2d761e0cbf983542c40,
       0x19a1e760c2dbf9835448c0,
       0x19a1e762d0cbf983544a40,
       0xfedcba98765432106840] (by decide +kernel)
  · exact via ⟨0,7,[1,2,0,0,0,0,3,2,1,1,5,2,3,2,2,2]⟩
      [] (by decide +kernel)
  · exact via ⟨1,1,[0,3,0,0,0,0,3,0,0,0,6,3,3,3,0,3]⟩
      [] (by decide +kernel)
  · exact via ⟨1,1,[0,0,0,0,0,0,4,2,0,0,4,2,2,2,2,6]⟩
      [0xafedcba98765432101340,
       0xafedc7654ba9832101430,
       0x14fedc7654ab9832011482,
       0x26fedc7654ba9832101484,
       0x26fedc7654ba9823101488,
       0x14fedcab98765432011842,
       0x26fedcba98765432101844,
       0x26fedcba98765423101848,
       0x1afedcba98765432101882,
       0xafecdba98765432012340,
       0xafecd7654ba9832012430,
       0x14fecd7654ab9832102481,
       0x26fecd7654ba9832012484,
       0x26fecd7654ba9823012488,
       0x14fecdab98765432102841,
       0x26fecdba98765432012844,
       0x26fecdba98765423012848,
       0x1afecdba98765432012881,
       0x9fedcba98765432103880,
       0x8fedcba98765432104340,
       0x8fedc7654ba9832104430,
       0x7fedcba98765432104444,
       0x7fedcba98765423104448,
       0x16fdec7654ba9832104481,
       0x16fdce7654ba9832014482,
       0x25d976f43cb102ea84484,
       0x25d976f43cb10e2a84488,
       0x16fdecba98765432104841,
       0x16fdceba98765432014842,
       0x25d97cb106f432ea84844,
       0x25d97cb106f43e2a84848,
       0x1fedcba98765432105480,
       0x1fedc7654ba9832105840,
       0x1fecdba98765432016480,
       0x1fecd7654ba9832016840,
       0xfedc7645ba8932101382,
       0xfedcba89764532101832,
       0xfecd7645ba8932012381,
       0xfecdba89764532012831] (by decide +kernel)
  · exact via ⟨0,4,[0,0,0,0,0,0,2,0,2,2,2,2,2,0,0,2]⟩
      [] (by decide +kernel)
  · exact via ⟨0,4,[0,0,0,0,2,2,2,2,0,0,0,2,2,0,0,2]⟩
      [] (by decide +kernel)
  · exact via ⟨0,6,[2,2,0,0,1,1,4,2,0,0,2,2,2,2,0,2]⟩
      [] (by decide +kernel)
  · exact via ⟨0,4,[0,0,0,0,0,0,2,0,2,2,2,2,0,0,2,2]⟩
      [] (by decide +kernel)
  · exact via ⟨0,6,[0,2,0,0,0,0,2,2,1,1,2,4,2,2,2,2]⟩
      [] (by decide +kernel)
  · exact via ⟨7,7,[0,24,0,12,0,0,12,0,0,0,24,12,18,6,30,6]⟩
      [] (by decide +kernel)
  · exact via ⟨1,1,[2,4,0,0,0,0,2,0,0,0,2,2,2,2,2,0]⟩
      [0xfedcba89764523104344,
       0xfedcba89764532104348] (by decide +kernel)
  · exact via ⟨1,1,[0,3,0,0,0,0,0,0,0,0,3,3,3,3,3,3]⟩
      [0xfedcba89764532104341,
       0x1fedcba89764523104344,
       0x1fedcba89764532104348] (by decide +kernel)
  · exact via ⟨1,1,[0,0,3,3,0,0,0,0,0,0,3,3,3,3,0,0]⟩
      [0xfedcba89764532104432,
       0xfecdab89764532014831] (by decide +kernel)
  · exact via ⟨1,1,[0,3,0,0,0,0,3,0,0,0,3,3,3,3,0,3]⟩
      [0x1fecdab89764532014831] (by decide +kernel)
  · exact via ⟨5,5,[12,6,12,0,0,0,6,0,0,0,6,6,24,12,12,0]⟩
      [0xfedcba89764532102432,
       0x1fedcba89764532102438,
       0x2fedcba89764532104432] (by decide +kernel)
  · exact via ⟨2,2,[3,3,0,0,0,0,9,3,0,0,3,3,6,6,3,6]⟩
      [0xafedcba98765432101340,
       0x2ffedcba98765431201444,
       0x2ffedcba98765413201448,
       0x23fedcba98675432011482,
       0x9fedcba98765432101830,
       0x32fedcab98765430121844,
       0x32fedcab98765403121848,
       0x1ffedc7654ba9832101881,
       0x21fedc6754ab9832011882,
       0x1cfecdab98765432011884,
       0x1cfecdab98765423011888,
       0xafecdab98765432012340,
       0x9fecdab98765432012430,
       0x32fecdba98765430212444,
       0x32fecdba98765403212448,
       0x21fecd7654ab9832102481,
       0x1ffecd6754ba9832012482,
       0x1cfedcba98765432102484,
       0x1cfedcba98765423102488,
       0x2ffecdab98765431022844,
       0x2ffecdab98765413022848,
       0x23fecdab98675432102881,
       0x8fedcba98765432103480,
       0x8fecdab98765432013880,
       0x7fedcba98765432104340,
       0x2c69d8ca107f5432eb4441,
       0x22fcdeba98765432014442,
       0xe59d7cb106f432ae84444,
       0xe59d7cb106f43a2e84448,
       0x29fedcba98765432104482,
       0x22fcedab98765432104841,
       0x2c698dac107f5432be4842,
       0xe597dbc106f432a8e4844,
       0xe597dbc106f43a28e4848,
       0x29fecdab98765432014881,
       0x6fedcba98765432105880,
       0x6fecdab98765432016480,
       0xfedcba89764532101834,
       0xfedcba89764523101838,
       0xfecdab89764532012434,
       0xfecdab89764523012438,
       0x3fedcba89764532104432,
       0x3fecdab89764532014831] (by decide +kernel)

theorem merge0192
    (h0064 : Frontier rows0064)
    (h0096 : Frontier rows0096)
    (h0128 : Frontier rows0128)
    (h0160 : Frontier rows0160) : Frontier rows0192 := by
  refine extend ?_ links0192
  unfold ext0192
  refine put (fetch h0064 25 rfl) ?_
  refine put (fetch h0064 31 rfl) ?_
  refine put (fetch h0096 0 rfl) ?_
  refine put (fetch h0096 3 rfl) ?_
  refine put (fetch h0096 13 rfl) ?_
  refine put (fetch h0096 17 rfl) ?_
  refine put (fetch h0096 20 rfl) ?_
  refine put (fetch h0096 22 rfl) ?_
  refine put (fetch h0096 31 rfl) ?_
  refine put (fetch h0128 1 rfl) ?_
  refine put (fetch h0128 8 rfl) ?_
  refine put (fetch h0128 23 rfl) ?_
  refine put (fetch h0128 25 rfl) ?_
  refine put (fetch h0128 26 rfl) ?_
  refine put (fetch h0128 28 rfl) ?_
  refine put (fetch h0128 30 rfl) ?_
  refine put (fetch h0160 0 rfl) ?_
  refine put (fetch h0160 10 rfl) ?_
  refine put (fetch h0160 12 rfl) ?_
  refine put (fetch h0160 17 rfl) ?_
  refine put (fetch h0160 23 rfl) ?_
  refine put (fetch h0160 24 rfl) ?_
  refine put (fetch h0160 25 rfl) ?_
  refine put (fetch h0160 26 rfl) ?_
  refine put (fetch h0160 27 rfl) ?_
  refine put (fetch h0160 28 rfl) ?_
  refine put (fetch h0160 30 rfl) ?_
  refine put (fetch h0160 31 rfl) ?_
  exact noItems

end Eight.Table
