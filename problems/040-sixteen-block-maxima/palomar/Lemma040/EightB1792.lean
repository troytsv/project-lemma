module

public import Lemma040.EightTable

@[expose] public section

namespace Eight.Table
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 12000000

def ext1792 : List Pos := [⟨4,[15,23,225,801,3106,12322]⟩,
  ⟨15,[32872,32880,35200,36352,61440,6177,4800,5440,6168]⟩,
  ⟨15,[32872,32880,35200,36352,61440,6177,8864,9504,10306,10264]⟩,
  ⟨15,[32872,32880,35200,36352,61440,6177,8864,10306,10264]⟩,
  ⟨5,[32844,32880,35200,36352,61440,6209,6210,8896,10260]⟩,
  ⟨15,[32872,32880,35200,36352,61440,6177,10274,17056,18456]⟩,
  ⟨4,[15,51,197,785,3092,12308]⟩,
  ⟨14,[15,51,197,1793,2324,4388]⟩,
  ⟨15,[33352,32880,33664,52224,61440,16577,16664,17184]⟩,
  ⟨15,[33352,32880,33664,52224,61440,16577,5440,10560]⟩,
  ⟨14,[15,51,449,1601,86]⟩,
  ⟨14,[15,51,449,1601,92]⟩,
  ⟨14,[15,51,449,1601,198]⟩,
  ⟨14,[15,51,449,1601,212]⟩,
  ⟨4,[15,51,449,1601,660]⟩,
  ⟨4,[15,51,449,1601,2118]⟩,
  ⟨14,[15,51,449,1601,2132,4184]⟩,
  ⟨4,[15,51,449,1601,2132,12354]⟩,
  ⟨4,[15,51,449,1601,2132]⟩,
  ⟨14,[15,51,449,1601,6210,92]⟩]

theorem links1792 : Linked ext1792 rows1792 := by
  unfold rows1792
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, True.intro⟩
  · exact via ⟨0,5,[1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]⟩
      [] (by decide +kernel)
  · exact via ⟨0,5,[1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]⟩
      [0x14fedcba9876543210005c,
       0x14fedcba9876453210006c,
       0x14fedcba98763254100074,
       0x14fedcba98763245100078,
       0x8feda976310c5b48200d4,
       0x8feda976310c54b8200d8,
       0x8feda9763105cb48200e4,
       0x8feda9763105c4b8200e8,
       0x8feda976130c5b4820154,
       0x8feda976130c54b820158,
       0x8feda9761305cb4820164,
       0x8feda9761305c4b820168,
       0x8feda931760c5b4820254,
       0x8feda931760c54b820258,
       0x8feda9317605cb4820264,
       0x8feda9317605c4b820268,
       0x8feda9c5b487631020286,
       0x8feda9c5b48761302028a,
       0x8feda9c5b483176020292,
       0x8feda9c5b4813760202a2,
       0x8feda9c54b87631020306,
       0x8feda9c54b8761302030a,
       0x8feda9c54b83176020312,
       0x8feda9c54b81376020322,
       0x14fedcb54321a987600382,
       0x8feda913760c5b4820454,
       0x8feda913760c54b820458,
       0x8feda9137605cb4820464,
       0x8feda9137605c4b820468,
       0x8feda95cb487631020486,
       0x8feda95cb48761302048a,
       0x8feda95cb483176020492,
       0x8feda95cb4813760204a2,
       0x8feda95c4b87631020506,
       0x8feda95c4b8761302050a,
       0x8feda95c4b83176020512,
       0x8feda95c4b81376020522,
       0x14fedcb45321a987600582,
       0x14fedcb32541a987600682,
       0x14fedcb32451a987600702,
       0x11fed51a9870c3b2460854,
       0x11fed51a9870c32b460858,
       0x11fed51a98703cb2460864,
       0x11fed51a98703c2b460868,
       0x11fed51c3b24a987060a82,
       0x11fed51c32b4a987060b02,
       0x11fed513cb24a987060c82,
       0x11fed513c2b4a987060d02,
       0x11fed15a9870c3b2461054,
       0x11fed15a9870c32b461058,
       0x11fed15a98703cb2461064,
       0x11fed15a98703c2b461068,
       0x11fed15c3b24a987061282,
       0x11fed15c32b4a987061302,
       0x11fed153cb24a987061482,
       0x11fed153c2b4a987061502,
       0x7fe598dcba47631022046,
       0x7fe598dcba4761302204a,
       0x7fe598dcba43176022052,
       0x12febdca98765432102054,
       0x12febdca98765423102058,
       0x7fe598dcba41376022062,
       0x12febdca98764532102064,
       0x12febdca98764523102068,
       0x7fe59876310dcba4220c2,
       0x7fe59876130dcba422142,
       0x7fe59831760dcba422242,
       0x12febdc54321a987602282,
       0x12febdc54231a987602302,
       0x7fe59813760dcba422442,
       0x12febdc45321a987602482,
       0x12febdc45231a987602502,
       0x1fe432dcba19876052842,
       0x1fe423dcba19876053042,
       0x7f5e98dcba47631024046,
       0x7f5e98dcba4761302404a,
       0x7f5e98dcba43176024052,
       0x12fbedca98765432104054,
       0x12fbedca98765423104058,
       0x7f5e98dcba41376024062,
       0x12fbedca98764532104064,
       0x12fbedca98764523104068,
       0x7f5e9876310dcba4240c2,
       0x7f5e9876130dcba424142,
       0x7f5e9831760dcba424242,
       0x12fbedc54321a987604282,
       0x12fbedc54231a987604302,
       0x7f5e9813760dcba424442,
       0x12fbedc45321a987604482,
       0x12fbedc45231a987604502,
       0x1f4e32dcba19876054842,
       0x1f4e23dcba19876055042,
       0xfedcba98765432106042,
       0x75fe98dcba47631028046,
       0x75fe98dcba4761302804a,
       0x75fe98dcba43176028052,
       0x12bfedca98765432108054,
       0x12bfedca98765423108058,
       0x75fe98dcba41376028062,
       0x12bfedca98764532108064,
       0x12bfedca98764523108068,
       0x75fe9876310dcba4280c2,
       0x75fe9876130dcba428142,
       0x75fe9831760dcba428242,
       0x12bfedc54321a987608282,
       0x12bfedc54231a987608302,
       0x75fe9813760dcba428442,
       0x12bfedc45321a987608482,
       0x12bfedc45231a987608502,
       0x14fe32dcba19876058842,
       0x14fe23dcba19876059042,
       0xefdcba9876543210a042,
       0xedfcba9876543210c042] (by decide +kernel)
  · exact via ⟨0,5,[1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]⟩
      [0xcfedcba98765432100056,
       0xcfedcba9876542310005a,
       0xdfedcba9876543210005c,
       0xcfedcba98764532100066,
       0xcfedcba9876452310006a,
       0xdfedcba9876453210006c,
       0xdfedcba98763254100074,
       0xdfedcba98763245100078,
       0xefedcba987654321000c6,
       0xefedcba987654231000ca,
       0xefedcba987632541000d2,
       0xffedcba987654321000d4,
       0xffedcba987654231000d8,
       0xefedcba987623541000e2,
       0xffedcba987645321000e4,
       0xffedcba987645231000e8,
       0xefedcba97865432100146,
       0xefedcba9786542310014a,
       0xefedcba97863254100152,
       0xffedcba97865432100154,
       0xffedcba97865423100158,
       0xefedcba97862354100162,
       0xffedcba97864532100164,
       0xffedcba97864523100168,
       0xefedcb87a965432100246,
       0xefedcb87a96542310024a,
       0xefedcb87a963254100252,
       0xffedcb87a965432100254,
       0xffedcb87a965423100258,
       0xefedcb87a962354100262,
       0xffedcb87a964532100264,
       0xffedcb87a964523100268,
       0xffedcb54321a987600286,
       0xffedcb54321a97860028a,
       0xffedcb5432187a9600292,
       0x10fedcba98765432100294,
       0x10fedcba98765423100298,
       0xffedcb5432178a96002a2,
       0x10fedcba987645321002a4,
       0x10fedcba987645231002a8,
       0xcfedcb54321a9876002c2,
       0xffedcb54231a987600306,
       0xffedcb54231a97860030a,
       0xffedcb5423187a9600312,
       0x10fedcba97865432100314,
       0x10fedcba97865423100318,
       0xffedcb5423178a9600322,
       0x10fedcba97864532100324,
       0x10fedcba97864523100328,
       0xcfedcb54231a987600342,
       0xdfedcb54321a987600382,
       0xefedcb78a965432100446,
       0xefedcb78a96542310044a,
       0xefedcb78a963254100452,
       0xffedcb78a965432100454,
       0xffedcb78a965423100458,
       0xefedcb78a962354100462,
       0xffedcb78a964532100464,
       0xffedcb78a964523100468,
       0xffedcb45321a987600486,
       0xffedcb45321a97860048a,
       0xffedcb4532187a9600492,
       0x10fedcb9a8765432100494,
       0x10fedcb9a8765423100498,
       0xffedcb4532178a96004a2,
       0x10fedcb9a87645321004a4,
       0x10fedcb9a87645231004a8,
       0xcfedcb45321a9876004c2,
       0xffedcb45231a987600506,
       0xffedcb45231a97860050a,
       0xffedcb4523187a9600512,
       0x10fedcb9a7865432100514,
       0x10fedcb9a7865423100518,
       0xffedcb4523178a9600522,
       0x10fedcb9a7864532100524,
       0x10fedcb9a7864523100528,
       0xcfedcb45231a987600542,
       0xdfedcb45321a987600582,
       0xdfedcb32541a987600682,
       0xdfedcb32451a987600702,
       0x11fedcba98765432100846,
       0x11fedcba9876542310084a,
       0x11fedcba98763254100852,
       0x14fedcba98765432100854,
       0x14fedcba98765423100858,
       0x11fedcba98762354100862,
       0x14fedcba98764532100864,
       0x14fedcba98764523100868,
       0x11fedcb54321a9876008c2,
       0x11fedcb54231a987600942,
       0x11fedcb32541a987600a42,
       0x14fedcb54321a987600a82,
       0x14fedcb54231a987600b02,
       0x11fedcb23541a987600c42,
       0x14fedcb45321a987600c82,
       0x14fedcb45231a987600d02,
       0x11fedbca98765432101046,
       0x11fedbca9876542310104a,
       0x11fedbca98763254101052,
       0x14fedbca98765432101054,
       0x14fedbca98765423101058,
       0x11fedbca98762354101062,
       0x14fedbca98764532101064,
       0x14fedbca98764523101068,
       0x11fedbc54321a9876010c2,
       0x11fedbc54231a987601142,
       0x11fedbc32541a987601242,
       0x14fedbc54321a987601282,
       0x14fedbc54231a987601302,
       0x11fedbc23541a987601442,
       0x14fedbc45321a987601482,
       0x14fedbc45231a987601502,
       0xfedcba98765432101842,
       0x11febdca98765432102046,
       0x11febdca9876542310204a,
       0x11febdca98763254102052,
       0x14febdca98765432102054,
       0x14febdca98765423102058,
       0x11febdca98762354102062,
       0x14febdca98764532102064,
       0x14febdca98764523102068,
       0x11febdc54321a9876020c2,
       0x11febdc54231a987602142,
       0x11febdc32541a987602242,
       0x14febdc54321a987602282,
       0x14febdc54231a987602302,
       0x11febdc23541a987602442,
       0x14febdc45321a987602482,
       0x14febdc45231a987602502,
       0xfecdba98765432102842,
       0xfecbda98765432103042,
       0x11fbedca98765432104046,
       0x11fbedca9876542310404a,
       0x11fbedca98763254104052,
       0x14fbedca98765432104054,
       0x14fbedca98765423104058,
       0x11fbedca98762354104062,
       0x14fbedca98764532104064,
       0x14fbedca98764523104068,
       0x11fbedc54321a9876040c2,
       0x11fbedc54231a987604142,
       0x11fbedc32541a987604242,
       0x14fbedc54321a987604282,
       0x14fbedc54231a987604302,
       0x11fbedc23541a987604442,
       0x14fbedc45321a987604482,
       0x14fbedc45231a987604502,
       0xfcedba98765432104842,
       0xfcebda98765432105042,
       0xfcbeda98765432106042,
       0x11bfedca98765432108046,
       0x11bfedca9876542310804a,
       0x11bfedca98763254108052,
       0x14bfedca98765432108054,
       0x14bfedca98765423108058,
       0x11bfedca98762354108062,
       0x14bfedca98764532108064,
       0x14bfedca98764523108068,
       0x11bfedc54321a9876080c2,
       0x11bfedc54231a987608142,
       0x11bfedc32541a987608242,
       0x14bfedc54321a987608282,
       0x14bfedc54231a987608302,
       0x11bfedc23541a987608442,
       0x14bfedc45321a987608482,
       0x14bfedc45231a987608502,
       0xcfedba98765432108842,
       0xcfebda98765432109042,
       0xcfbeda9876543210a042,
       0xcbfeda9876543210c042] (by decide +kernel)
  · exact via ⟨0,5,[3,2,1,1,1,1,2,1,1,1,1,1,1,1,0,0]⟩
      [] (by decide +kernel)
  · exact via ⟨0,5,[3,2,1,1,1,1,2,1,1,1,1,1,1,1,0,0]⟩
      [] (by decide +kernel)
  · exact via ⟨0,4,[2,2,2,2,2,0,2,0,0,0,0,2,0,0,0,0]⟩
      [] (by decide +kernel)
  · exact via ⟨0,10,[3,0,1,1,1,1,3,1,1,1,1,3,6,3,3,3]⟩
      [] (by decide +kernel)
  · exact via ⟨0,6,[0,0,3,1,1,1,4,1,1,1,1,2,2,2,0,2]⟩
      [] (by decide +kernel)
  · exact via ⟨0,5,[0,0,1,1,1,1,3,1,1,1,1,1,2,1,1,2]⟩
      [] (by decide +kernel)
  · exact via ⟨0,7,[0,0,1,1,1,1,1,1,1,1,1,3,3,3,3,3]⟩
      [0x2fecdba98765432102841,
       0x2fecdba98765432012842,
       0x1fedcba98765432102844,
       0x1fedcba98764523102848,
       0x1fedcba98763254102850,
       0x1fedcba98762345102860,
       0x1fedc65432ba9871028c0,
       0x1fedc64523ba987102940,
       0x1fedc63254ba987102a40,
       0x1fedc62345ba987102c40,
       0x2fcedba98765432104841,
       0x2fcedba98765432014842,
       0x1fdecba98765432104844,
       0x1fdecba98764523104848,
       0x1fdecba98763254104850,
       0x1fdecba98762345104860,
       0x1fdec65432ba9871048c0,
       0x1fdec64523ba987104940,
       0x1fdec63254ba987104a40,
       0x1fdec62345ba987104c40,
       0xfedcba98765432106840] (by decide +kernel)
  · exact via ⟨0,6,[1,0,1,1,1,1,2,1,1,1,1,2,2,2,1,2]⟩
      [0xcdefc5a897b1643202818,
       0xcdefc5a897b4316202824,
       0x3fedcba98765432102828] (by decide +kernel)
  · exact via ⟨0,6,[0,0,3,1,1,1,4,1,1,1,1,2,2,2,0,2]⟩
      [] (by decide +kernel)
  · exact via ⟨0,6,[0,0,1,3,1,1,4,1,1,1,1,2,2,2,0,2]⟩
      [] (by decide +kernel)
  · exact via ⟨0,6,[0,0,1,1,1,1,4,3,1,1,1,2,2,2,0,2]⟩
      [] (by decide +kernel)
  · exact via ⟨0,5,[0,0,1,1,1,1,3,1,1,1,1,1,2,1,1,2]⟩
      [] (by decide +kernel)
  · exact via ⟨0,6,[0,0,1,1,1,1,2,1,1,1,1,2,2,2,2,3]⟩
      [0x10cedf6a897b0543211818,
       0x10cedf6a897b4305211824,
       0x5fedcba98765432101828,
       0x4fecdba98765432102841,
       0x4fecdba98765432012842,
       0x3fedcba98765432102844,
       0x2fedcba98765432102848,
       0x3fedcba98763254102850,
       0x2fedcba98763254102860,
       0x1fedcba987654321028c0,
       0x1fedcb9a7865432102940,
       0x1fedcb87a965432102a40,
       0x1fedcb789a65432102c40,
       0x4fcedba98765432104841,
       0x4fcedba98765432014842,
       0x3fdecba98765432104844,
       0x2fdecba98765432104848,
       0x3fdecba98763254104850,
       0x2fdecba98763254104860,
       0x1fdecba987654321048c0,
       0x1fdecb9a7865432104940,
       0x1fdecb87a965432104a40,
       0x1fdecb789a65432104c40,
       0xfedcba98765432106840] (by decide +kernel)
  · exact via ⟨0,5,[1,0,1,1,1,1,4,1,1,1,1,1,3,0,0,2]⟩
      [] (by decide +kernel)
  · exact via ⟨0,4,[0,0,0,0,0,0,3,1,2,2,1,1,1,2,0,1]⟩
      [] (by decide +kernel)
  · exact via ⟨0,7,[1,1,1,1,1,1,2,1,1,2,2,2,2,2,1,2]⟩
      [0x7fedcba98765432102814,
       0x7fedcba98765423102818,
       0x7fedcba98764532102824,
       0x7fedcba98764523102828] (by decide +kernel)
  · exact via ⟨0,5,[0,0,1,1,1,1,3,1,1,1,1,1,2,1,1,2]⟩
      [] (by decide +kernel)
  · exact via ⟨1,1,[0,0,0,0,0,0,3,0,0,3,3,3,3,3,0,3]⟩
      [] (by decide +kernel)
  · exact via ⟨1,1,[0,0,1,1,1,1,2,1,1,2,2,2,2,1,1,3]⟩
      [0xfedcb789a65432102843] (by decide +kernel)
  · exact via ⟨1,1,[0,0,0,0,0,0,6,0,0,0,0,0,6,0,0,6]⟩
      [0x6fedcba98765432101814,
       0x6fedcba98765423101818,
       0x6fedcba98764532101824,
       0x6fedcba98764523101828,
       0x5fedcba98765432101841,
       0x5fedcba98765432011842,
       0x4fedcba98765432102340,
       0x4fedcb9a78654321024c0,
       0x3fecdba98765432102841,
       0x3fecdba98765432012842,
       0x1f607e8dbcaf5439212844,
       0x1f607e8dbcaf5493212848,
       0x1f607e8dbcaf3954212850,
       0x1f607e8dbcaf9354212860,
       0x1ee07684359fdcba2128c0,
       0x1ee07683495fdcba212940,
       0x1ee07685943fdcba212a40,
       0x1ee07689534fdcba212c40,
       0x4fdecba98765432104340,
       0x4fdecb9a78654321044c0,
       0x3fcedba98765432104841,
       0x3fcedba98765432014842,
       0x1f670e8dbcaf5439214844,
       0x1f670e8dbcaf5493214848,
       0x1f670e8dbcaf3954214850,
       0x1f670e8dbcaf9354214860,
       0x1ee70684359fdcba2148c0,
       0x1ee70683495fdcba214940,
       0x1ee70685943fdcba214a40,
       0x1ee70689534fdcba214c40,
       0x2fedcba98765432106840,
       0xfedcb87a964523102314,
       0xfedcb87a964532102318,
       0xfedcb87a965423102324,
       0xfedcb87a965432102328,
       0xfedcb789a64523102494,
       0xfedcb789a64532102498,
       0xfedcb789a654231024a4,
       0xfedcb789a654321024a8,
       0xfdecb87a964523104314,
       0xfdecb87a964532104318,
       0xfdecb87a965423104324,
       0xfdecb87a965432104328,
       0xfdecb789a64523104494,
       0xfdecb789a64532104498,
       0xfdecb789a654231044a4,
       0xfdecb789a654321044a8] (by decide +kernel)
  · exact via ⟨0,5,[3,2,1,1,1,1,2,1,1,1,1,1,1,1,0,0]⟩
      [] (by decide +kernel)
  · exact via ⟨0,4,[0,0,0,0,0,0,2,2,2,2,0,2,2,0,0,2]⟩
      [] (by decide +kernel)
  · exact via ⟨0,7,[2,0,2,2,2,2,5,1,0,1,0,2,3,0,0,4]⟩
      [] (by decide +kernel)
  · exact via ⟨0,6,[1,1,1,1,1,1,2,1,1,1,1,2,1,1,1,2]⟩
      [] (by decide +kernel)
  · exact via ⟨0,5,[1,0,1,1,1,0,2,1,1,1,1,3,1,1,1,2]⟩
      [] (by decide +kernel)
  · exact via ⟨0,33,[4,4,6,6,6,6,10,6,6,6,6,10,9,7,5,13]⟩
      [0x20fedcba98765432101842,
       0x1fb05cd1643fa9872e2340,
       0x1fb05cd4316fa9872e24c0,
       0x11fedcba98765432102540,
       0x1fb05cfa987d16432e2818,
       0x1fb05cfa987d43162e2824,
       0x11fedc65432ba987102828,
       0x21b4e351d0cfa987264841,
       0x1fdecba98765432104842,
       0xfedcba98765432104848,
       0xfedcba98763254104860,
       0xfedc65432ba987104940,
       0xfedc63254ba987104c40] (by decide +kernel)
  · exact via ⟨0,7,[0,0,3,1,2,2,5,2,0,2,0,2,2,2,0,3]⟩
      [] (by decide +kernel)
  · exact via ⟨0,5,[0,0,1,2,1,0,2,1,1,1,1,3,1,2,0,2]⟩
      [] (by decide +kernel)
  · exact via ⟨0,5,[0,0,1,1,1,1,3,2,0,2,0,1,2,1,1,2]⟩
      [] (by decide +kernel)

theorem merge1792
    (h0416 : Frontier rows0416)
    (h0544 : Frontier rows0544)
    (h0576 : Frontier rows0576)
    (h0608 : Frontier rows0608)
    (h0640 : Frontier rows0640)
    (h1184 : Frontier rows1184)
    (h1504 : Frontier rows1504)
    (h1536 : Frontier rows1536)
    (h1568 : Frontier rows1568)
    (h1696 : Frontier rows1696)
    (h1760 : Frontier rows1760) : Frontier rows1792 := by
  refine extend ?_ links1792
  unfold ext1792
  refine put (fetch h0416 28 rfl) ?_
  refine put (fetch h0544 22 rfl) ?_
  refine put (fetch h0576 0 rfl) ?_
  refine put (fetch h0608 28 rfl) ?_
  refine put (fetch h0608 30 rfl) ?_
  refine put (fetch h0640 15 rfl) ?_
  refine put (fetch h1184 30 rfl) ?_
  refine put (fetch h1504 13 rfl) ?_
  refine put (fetch h1536 14 rfl) ?_
  refine put (fetch h1568 7 rfl) ?_
  refine put (fetch h1696 14 rfl) ?_
  refine put (fetch h1696 15 rfl) ?_
  refine put (fetch h1696 16 rfl) ?_
  refine put (fetch h1696 17 rfl) ?_
  refine put (fetch h1760 0 rfl) ?_
  refine put (fetch h1760 6 rfl) ?_
  refine put (fetch h1760 27 rfl) ?_
  refine put (fetch h1760 29 rfl) ?_
  refine put (fetch h1760 30 rfl) ?_
  refine put (fetch h1760 31 rfl) ?_
  exact noItems

end Eight.Table
