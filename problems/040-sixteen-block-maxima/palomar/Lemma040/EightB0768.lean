module

public import Lemma040.EightTable

@[expose] public section

namespace Eight.Table
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 12000000

def ext0768 : List Pos := [⟨14,[15,23,225,353,1570,2104]⟩,
  ⟨4,[33184,33216,36352,61440,4737,4738,8964,5384]⟩,
  ⟨4,[33184,33216,36352,61440,4737,4738,8964]⟩,
  ⟨14,[15,23,225,353,1570,6180,900]⟩,
  ⟨4,[15,23,225,353,1570,6180]⟩,
  ⟨4,[33184,33216,36352,61440,4737,8834,17153]⟩,
  ⟨14,[15,23,225,801,1122,2372,4482]⟩,
  ⟨14,[33184,33216,36352,61440,4737,8834,4868,9473]⟩,
  ⟨4,[33184,33216,36352,61440,4737,8834,4868]⟩,
  ⟨14,[15,23,225,801,1122,2434]⟩,
  ⟨14,[15,23,225,801,1122,6180,2434]⟩,
  ⟨4,[33184,33216,36352,61440,4737,9345,8962,5380]⟩,
  ⟨4,[33184,33216,36352,61440,4737,9345,8962]⟩,
  ⟨14,[33184,33216,36352,61440,4737,8834,5378,17156]⟩,
  ⟨4,[33184,33216,36352,61440,4737,8834,5378]⟩,
  ⟨4,[15,23,225,801,1346,2690]⟩,
  ⟨4,[33072,33216,36352,61440,4865,4866,8784]⟩,
  ⟨4,[15,23,225,801,1346,6178]⟩,
  ⟨14,[15,23,225,801,3106,450]⟩,
  ⟨14,[15,23,225,1793,312]⟩,
  ⟨14,[15,23,225,1793,354]⟩,
  ⟨14,[15,23,225,1793,2338,312]⟩,
  ⟨14,[15,23,225,1793,2338,344]⟩,
  ⟨14,[15,23,225,1793,2338,356]⟩,
  ⟨14,[15,23,225,1793,2338,452]⟩,
  ⟨14,[15,23,225,1793,2338,612]⟩,
  ⟨14,[15,23,225,1793,2338,706]⟩,
  ⟨14,[15,23,225,1793,2338,2340]⟩,
  ⟨14,[15,23,225,1793,2338,2372,4644]⟩,
  ⟨4,[15,23,225,1793,2338,2372]⟩,
  ⟨14,[15,23,225,1793,2338,2628,4388]⟩,
  ⟨4,[33184,33216,36352,61440,4737,9346,8964,17665]⟩,
  ⟨4,[33184,33216,36352,61440,4737,9346,17154]⟩,
  ⟨4,[15,23,225,1793,2338,2628]⟩,
  ⟨4,[15,23,225,1793,2338,4388]⟩,
  ⟨14,[15,23,225,1793,2338,4420,312]⟩,
  ⟨14,[15,23,225,1793,2338,4420,408]⟩,
  ⟨14,[15,23,225,1793,2338,4420,676]⟩,
  ⟨14,[15,23,225,1793,2338,4420,1572]⟩,
  ⟨14,[33184,33216,36352,61440,4737,9346,8964,5377]⟩,
  ⟨4,[33184,33216,36352,61440,4737,9346,8964,5384]⟩,
  ⟨14,[33184,33216,36352,61440,4737,9346,8964,8800]⟩,
  ⟨4,[33184,33216,36352,61440,4737,9346,8964,10337,16994]⟩,
  ⟨4,[33184,33216,36352,61440,4737,9346,8964,10337,4706]⟩]

theorem links0768 : Linked ext0768 rows0768 := by
  unfold rows0768
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, True.intro⟩
  · exact via ⟨2,2,[3,0,6,0,0,0,0,3,6,6,3,3,3,6,0,3]⟩
      [0x2bfedcba98765432101262,
       0x2afedcba98765432104262,
       0x2b71da0c98f65432eb4660] (by decide +kernel)
  · exact via ⟨1,1,[2,0,0,0,0,0,0,2,2,2,2,2,2,2,2,4]⟩
      [0xfb9aecd8765432014262] (by decide +kernel)
  · exact via ⟨1,1,[6,0,0,0,0,0,0,0,0,0,6,0,0,6,0,0]⟩
      [0x1fb9aecd8765432014262] (by decide +kernel)
  · exact via ⟨2,2,[0,0,6,0,0,0,0,6,9,6,3,0,3,6,0,6]⟩
      [0xfedcba98765432102461,
       0x2fedcba98765432102861,
       0x2fb9aecd8765432014262,
       0x709c1ad8f65432be4660,
       0x1fedcba98765432104903] (by decide +kernel)
  · exact via ⟨1,1,[0,0,0,0,0,0,0,2,2,2,2,2,2,2,2,6]⟩
      [0x3fedcba98765432102861,
       0x3fb9aecd8765432014262] (by decide +kernel)
  · exact via ⟨1,1,[0,1,2,0,0,0,0,2,2,3,2,1,2,3,1,3]⟩
      [0x4fedcba98765432102861,
       0x4fb9aecd8765432014262,
       0x1fedcba98765432104509,
       0x1fedcba98765342104511,
       0xfedcba98765432104903] (by decide +kernel)
  · exact via ⟨4,4,[3,3,12,0,0,0,0,3,6,12,9,3,9,12,3,3]⟩
      [0x2fb9aecd876543201190a,
       0x2fb9aecd8765342011912,
       0x5fedcba98765432102861,
       0x5fb9aecd8765432014262,
       0x2fedcba98765432104509,
       0x2fedcba98765342104511,
       0xfedcba9876534210488c,
       0xfedcba98765432104894,
       0x71da0c98f65342eb800f,
       0x71da0c98f65432eb8017] (by decide +kernel)
  · exact via ⟨1,1,[1,1,1,0,0,0,0,2,2,3,2,1,2,3,1,2]⟩
      [0xefedcba97865431021302,
       0x2efedcba98765432101501,
       0x2efb9aecd8765432011502,
       0x12fecdba97865430211504,
       0x2ffedcba98765432101508,
       0x2ffedcba98765342101510,
       0x26fb9aecd8765432011902,
       0x2e71da0c98f65432eb1d00,
       0x30fedcba98765432102260,
       0x8fecdba97865410322308,
       0x8fecdba97865140322310,
       0xefb9aecd7865431202501,
       0x14fb9adec7865430212901,
       0xe829c0ad7f65431be3900,
       0x14fdceba97865430124302,
       0x26fedcba98765432104501,
       0xe80da2c97f65431eb4700,
       0x2e709c1ad8f65432be5500,
       0xfedcba98765432101464,
       0x6fedcba98765432102861,
       0x6fb9aecd8765432014262,
       0x1fedcba9876534210488c,
       0x1fedcba98765432104894,
       0x171da0c98f65342eb800f,
       0x171da0c98f65432eb8017] (by decide +kernel)
  · exact via ⟨0,5,[1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]⟩
      [0x2bfedcba98765432100138,
       0x2bfedbca98756431200158,
       0x2cfedcba98765432100198,
       0xefedb9c78a65432010262,
       0xefed9bc78a56430210264,
       0x2dfedcba987654321002a4,
       0x2dfedbca987564312002c2,
       0x12fedc9a657b8432010382,
       0x12fed9ca6578b430210384,
       0xefedb97c8a65432010462,
       0xefed9b7c8a56430210464,
       0x2dfedcb9a87654321004a4,
       0x2dfedbc9a87564312004c2,
       0x12fedc96a57b8432010582,
       0x12fed9c6a578b430210584,
       0x2efedcba98765432100624,
       0x2efedbca98756431200642,
       0xbfeda6cb5897431020982,
       0xd43210ba9cde6578f0984,
       0x24fedcb765a98432100a24,
       0x1443210ecdb9a6587f0a42,
       0x1643201edcb9a6578f0a44,
       0x2843201ba9dce6578f0a84,
       0x24fedcb675a98432100c24,
       0x1443210cedb9a6587f0c42,
       0x1643201decb9a6578f0c44,
       0x2843201ab9dce6578f0c84,
       0xd43201ba9ced6587f1182,
       0xbfed6acb5879430121184,
       0x1643210edcba96587f1222,
       0x1443201ecdba96578f1224,
       0x24fedbc765a89431201242,
       0x2843210ba9dec6587f1282,
       0x1643210decba96587f1422,
       0x1443201cedba96578f1424,
       0x24fedbc675a89431201442,
       0x2843210ab9dec6587f1482,
       0xa43120ba9edc6587f2122,
       0x1043012ba9edc6578f2124,
       0x1043021ba9ecd6587f2142,
       0xa43102ba9ecd6578f2144,
       0x18327e5baf6d410c892182,
       0x183275ebaf64d108c92184,
       0x43012ecdba96578f2224,
       0x43021ecdb9a6587f2242,
       0x43012cedba96578f2424,
       0x43021cedb9a6587f2442,
       0xa41320ba9edc6587f4122,
       0x1040312ba9edc6578f4124,
       0x1040321ba9ecd6587f4142,
       0xa41302ba9ecd6578f4144,
       0x18372e5baf6d410c894182,
       0x183725ebaf64d108c94184,
       0x40312ecdba96578f4224,
       0x40321ecdb9a6587f4242,
       0x40312cedba96578f4424,
       0x40321cedb9a6587f4442,
       0xa14320ba9edc6587f8122,
       0x1004312ba9edc6578f8124,
       0x1004321ba9ecd6587f8142,
       0xa14302ba9ecd6578f8144,
       0x18732e5baf6d410c898182,
       0x187325ebaf64d108c98184,
       0x4312ecdba96578f8224,
       0x4321ecdb9a6587f8242,
       0x4312cedba96578f8424,
       0x4321cedb9a6587f8442] (by decide +kernel)
  · exact via ⟨0,4,[2,2,2,2,2,0,2,0,2,0,0,0,0,0,0,0]⟩
      [] (by decide +kernel)
  · exact via ⟨0,6,[4,2,2,1,1,2,2,2,2,2,2,0,0,0,0,0]⟩
      [] (by decide +kernel)
  · exact via ⟨0,5,[1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]⟩
      [0x1fedcba98765432100158,
       0xfedcba98765432100164,
       0x27feda7c95b864310201c4,
       0x1fedbca89756432100238,
       0xfedbca89756432100264,
       0x27fed7ac59b684310202a4,
       0xfedcb765a98432100324,
       0xfedbc756a89432100344,
       0x29feda7c85b96431020384,
       0x29feda7b96c85431020464,
       0x27fed7ab68c59431020544,
       0x27feda7b86c95431020624,
       0x27fedcba98756431200944,
       0x27fedcb756a98431200a24,
       0x29fedcba89756431200a44,
       0x2b43201b9aecd6587f0a84,
       0x2b43201ecdb9a6587f0c44,
       0x29fedbca98765431201124,
       0x27fedbc765a89431201144,
       0x2b43210ba9edc6587f1184,
       0x27fedbca89765431201224,
       0x2b43210edcba96587f1424,
       0x343201ecdb9a6587f2144,
       0x343210edcba96587f2224,
       0x342301ecdb9a6587f4144,
       0x342310edcba96587f4224,
       0x324301ecdb9a6587f8144,
       0x324310edcba96587f8224] (by decide +kernel)
  · exact via ⟨0,5,[1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]⟩
      [0x21fedcba98765432100138,
       0x22fedcba98765432100158,
       0x23fedcba98765432100164,
       0x22fedcba98675432100198,
       0x23fedcba986754321001a4,
       0x1efedc9ba57684320101c2,
       0x24fedcba987654321001c4,
       0x22fedcb765a98432100238,
       0x15fedc9b78a65432010262,
       0x25fedcba98765432100264,
       0x15fedc9b786a54320102a2,
       0x25fedcba986754321002a4,
       0x26fedcba987654321002c2,
       0x23fedcb765a98432100324,
       0x15fedc9a65b78432010342,
       0x25fedcb765a98432100344,
       0x15fedc9a657b8432010382,
       0x25fedcb7659a8432100384,
       0x22fedcb675a98432100438,
       0x15fedc97b8a65432010462,
       0x25fedcb9a8765432100464,
       0x15fedc97b86a54320104a2,
       0x25fedcb9a86754321004a4,
       0x26fedcb9a87654321004c2,
       0x23fedcb675a98432100524,
       0x15fedc96a5b78432010542,
       0x25fedcb675a98432100544,
       0x15fedc96a57b8432010582,
       0x25fedcb6759a8432100584,
       0x1efedc9768ba5432010622,
       0x24fedcb765a98432100624,
       0x26fedcb765a98432100642,
       0x26fedcb7659a8432100682,
       0x27fedcba98765432100924,
       0xcfedc2a91b43876050942,
       0x29fedcba98765432100944,
       0xcfedc2a914b3876050982,
       0x29fedcba98675432100984,
       0xcfedc2b43a91876050a22,
       0x29fedcb765a98432100a24,
       0x1bfedc5b97a86432010a42,
       0x2dfedcba98765432100a44,
       0x1bfedc5b978a6432010a82,
       0x2dfedcba98675432100a84,
       0xcfedc24b3a91876050c22,
       0x29fedcb675a98432100c24,
       0x1bfedc59b7a86432010c42,
       0x2dfedcb9a8765432100c44,
       0x1bfedc59b78a6432010c82,
       0x2dfedcb9a8675432100c84,
       0x10fed43cb2a91876051122,
       0x2efedcba98765432101124,
       0x1dfed97cb5a86432011142,
       0x3fedcba98765432101144,
       0x1dfed97cb58a6432011182,
       0x3fedcba98675432101184,
       0x1dfed97a86cb5432011222,
       0x3fedcb765a98432101224,
       0xfedcba98765432101242,
       0xfedcba98675432101282,
       0x1dfed978a6cb5432011422,
       0x3fedcb675a98432101424,
       0xfedcb9a8765432101442,
       0xfedcb9a8675432101482,
       0x10fe4d3cb2a91876052122,
       0x2efecdba98765432102124,
       0x1dfe9d7cb5a86432012142,
       0x3fecdba98765432102144,
       0x1dfe9d7cb58a6432012182,
       0x3fecdba98675432102184,
       0x1dfe9d7a86cb5432012222,
       0x3fecdb765a98432102224,
       0xfecdba98765432102242,
       0xfecdba98675432102282,
       0x1dfe9d78a6cb5432012422,
       0x3fecdb675a98432102424,
       0xfecdb9a8765432102442,
       0xfecdb9a8675432102482,
       0x10f4ed3cb2a91876054122,
       0x2efcedba98765432104124,
       0x1df9ed7cb5a86432014142,
       0x3fcedba98765432104144,
       0x1df9ed7cb58a6432014182,
       0x3fcedba98675432104184,
       0x1df9ed7a86cb5432014222,
       0x3fcedb765a98432104224,
       0xfcedba98765432104242,
       0xfcedba98675432104282,
       0x1df9ed78a6cb5432014422,
       0x3fcedb675a98432104424,
       0xfcedb9a8765432104442,
       0xfcedb9a8675432104482,
       0x104fed3cb2a91876058122,
       0x2ecfedba98765432108124,
       0x1d9fed7cb5a86432018142,
       0x3cfedba98765432108144,
       0x1d9fed7cb58a6432018182,
       0x3cfedba98675432108184,
       0x1d9fed7a86cb5432018222,
       0x3cfedb765a98432108224,
       0xcfedba98765432108242,
       0xcfedba98675432108282,
       0x1d9fed78a6cb5432018422,
       0x3cfedb675a98432108424,
       0xcfedb9a8765432108442,
       0xcfedb9a8675432108482] (by decide +kernel)
  · exact via ⟨0,5,[1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]⟩
      [0x20fedcba98765432100138,
       0x20fedcba98756432100158,
       0x21fedcba98765432100162,
       0x21fedcba98765431200164,
       0x20fedcba98576432100198,
       0x21fedcba986754321001a2,
       0x21fedcba986754312001a4,
       0x21fedcba986574321001c2,
       0x21fedcba986574312001c4,
       0x20fedcba89765432100238,
       0x20fedcba89756432100258,
       0x21fedcba89765432100262,
       0x21fedcba89765431200264,
       0x20fedcba89576432100298,
       0x21fedcba896754321002a2,
       0x21fedcba896754312002a4,
       0x21fedcba896574321002c2,
       0x21fedcba896574312002c4,
       0x21fedcb765a98432100322,
       0x21fedcb765a98431200324,
       0x21fedcb765a89432100342,
       0x21fedcb765a89431200344,
       0x21fedcb7658a9432100382,
       0x21fedcb7658a9431200384,
       0x20fedcb8a9765432100438,
       0x20fedcb8a9756432100458,
       0x21fedcb8a9765432100462,
       0x21fedcb8a9765431200464,
       0x20fedcb8a9576432100498,
       0x21fedcb8a96754321004a2,
       0x21fedcb8a96754312004a4,
       0x21fedcb8a96574321004c2,
       0x21fedcb8a96574312004c4,
       0x21fedcb675a98432100522,
       0x21fedcb675a98431200524,
       0x21fedcb675a89432100542,
       0x21fedcb675a89431200544,
       0x21fedcb6758a9432100582,
       0x21fedcb6758a9431200584,
       0x21fedcb657a98432100622,
       0x21fedcb657a98431200624,
       0x21fedcb657a89432100642,
       0x21fedcb657a89431200644,
       0x21fedcb6578a9432100682,
       0x21fedcb6578a9431200684,
       0xfedcba98765432100922,
       0xfedcba98765431200924,
       0xfedcba98756432100942,
       0xfedcba98756431200944,
       0xfedcba98576432100982,
       0xfedcba98576431200984,
       0xfedcba89765432100a22,
       0xfedcba89765431200a24,
       0xfedcba89756432100a42,
       0xfedcba89756431200a44,
       0xfedcba89576432100a82,
       0xfedcba89576431200a84,
       0xfedcb8a9765432100c22,
       0xfedcb8a9765431200c24,
       0xfedcb8a9756432100c42,
       0xfedcb8a9756431200c44,
       0xfedcb8a9576432100c82,
       0xfedcb8a9576431200c84,
       0xfedbca98765432101122,
       0xfedbca98765431201124,
       0xfedbca98756432101142,
       0xfedbca98756431201144,
       0xfedbca98576432101182,
       0xfedbca98576431201184,
       0xfedbca89765432101222,
       0xfedbca89765431201224,
       0xfedbca89756432101242,
       0xfedbca89756431201244,
       0xfedbca89576432101282,
       0xfedbca89576431201284,
       0xfedbc8a9765432101422,
       0xfedbc8a9765431201424,
       0xfedbc8a9756432101442,
       0xfedbc8a9756431201444,
       0xfedbc8a9576432101482,
       0xfedbc8a9576431201484,
       0xfebdca98765432102122,
       0xfebdca98765431202124,
       0xfebdca98756432102142,
       0xfebdca98756431202144,
       0xfebdca98576432102182,
       0xfebdca98576431202184,
       0xfebdca89765432102222,
       0xfebdca89765431202224,
       0xfebdca89756432102242,
       0xfebdca89756431202244,
       0xfebdca89576432102282,
       0xfebdca89576431202284,
       0xfebdc8a9765432102422,
       0xfebdc8a9765431202424,
       0xfebdc8a9756432102442,
       0xfebdc8a9756431202444,
       0xfebdc8a9576432102482,
       0xfebdc8a9576431202484,
       0xfbedca98765432104122,
       0xfbedca98765431204124,
       0xfbedca98756432104142,
       0xfbedca98756431204144,
       0xfbedca98576432104182,
       0xfbedca98576431204184,
       0xfbedca89765432104222,
       0xfbedca89765431204224,
       0xfbedca89756432104242,
       0xfbedca89756431204244,
       0xfbedca89576432104282,
       0xfbedca89576431204284,
       0xfbedc8a9765432104422,
       0xfbedc8a9765431204424,
       0xfbedc8a9756432104442,
       0xfbedc8a9756431204444,
       0xfbedc8a9576432104482,
       0xfbedc8a9576431204484,
       0xbfedca98765432108122,
       0xbfedca98765431208124,
       0xbfedca98756432108142,
       0xbfedca98756431208144,
       0xbfedca98576432108182,
       0xbfedca98576431208184,
       0xbfedca89765432108222,
       0xbfedca89765431208224,
       0xbfedca89756432108242,
       0xbfedca89756431208244,
       0xbfedca89576432108282,
       0xbfedca89576431208284,
       0xbfedc8a9765432108422,
       0xbfedc8a9765431208424,
       0xbfedc8a9756432108442,
       0xbfedc8a9756431208444,
       0xbfedc8a9576432108482,
       0xbfedc8a9576431208484] (by decide +kernel)
  · exact via ⟨0,4,[2,2,2,1,1,2,0,0,2,0,0,2,0,0,0,0]⟩
      [] (by decide +kernel)
  · exact via ⟨0,4,[2,2,0,0,0,2,2,2,2,0,0,2,0,0,0,0]⟩
      [] (by decide +kernel)
  · exact via ⟨0,6,[0,0,1,1,2,4,2,2,0,4,0,0,2,2,0,2]⟩
      [] (by decide +kernel)
  · exact via ⟨0,6,[0,0,1,1,2,4,2,2,0,2,2,0,2,2,0,2]⟩
      [] (by decide +kernel)
  · exact via ⟨0,6,[0,0,1,1,2,4,2,2,0,2,2,0,2,0,2,2]⟩
      [] (by decide +kernel)
  · exact via ⟨0,5,[0,0,0,0,3,1,3,1,1,2,2,0,1,2,1,1]⟩
      [] (by decide +kernel)
  · exact via ⟨0,6,[0,0,0,0,2,2,4,2,2,2,1,1,1,2,1,2]⟩
      [] (by decide +kernel)
  · exact via ⟨0,6,[0,0,1,1,4,2,2,2,0,1,3,0,1,1,2,2]⟩
      [] (by decide +kernel)
  · exact via ⟨0,5,[0,0,1,1,3,2,2,1,0,1,1,1,1,1,1,2]⟩
      [] (by decide +kernel)
  · exact via ⟨3,3,[3,3,0,1,0,0,7,5,5,7,5,5,5,5,5,0]⟩
      [0x4fedcba987654321014a0,
       0x4fedcba97865432101520,
       0x3fedcba987654321022a0,
       0x3fedcba97865432102320,
       0x2fedcba98765432102860,
       0x1fedcba98765432104490,
       0x1fedcba97865432104510,
       0xfedcba98765432104890,
       0xfedcba97865432104910] (by decide +kernel)
  · exact via ⟨1,1,[0,0,0,0,0,0,3,0,0,3,0,3,3,3,3,3]⟩
      [] (by decide +kernel)
  · exact via ⟨1,1,[0,0,0,0,3,3,3,0,0,3,0,0,3,3,0,3]⟩
      [0xfedc876ba9543210430c,
       0xfedcba9876543210484c] (by decide +kernel)
  · exact via ⟨3,3,[0,0,0,0,0,0,8,4,4,8,4,4,6,6,6,6]⟩
      [0x9fedcba987654321012a0,
       0x9fedcba97865432101320,
       0x9fedc876ba95432101460,
       0x8fedcba987654321014a0,
       0x8fedcba97865432101520,
       0x9fedc786ba95432101860,
       0x8fedcab987654321018a0,
       0x8fedcab97865432101920,
       0x9fecdba98764532102290,
       0x9fecdba97864532102310,
       0x9fecd876ba94532102450,
       0x8fecdba98764532102490,
       0x8fecdba97864532102510,
       0x9fecd786ba94532102850,
       0x8fecdab98764532102890,
       0x8fecdab97864532102910,
       0x2fdec876ba95432104290,
       0x2fdce876ba945321042a0,
       0x2fdec876ab95432104310,
       0x2fdce876ab94532104320,
       0x2fdecba98765432104450,
       0x2fdceba98764532104460,
       0x2fdecab98765432104850,
       0x2fdceab98764532104860,
       0xfecd786ab945321014a1,
       0xfecd786ab945320114a2,
       0xfecd786ba94532101521,
       0xfecd786ba94532011522,
       0xfecd876ab945321018a1,
       0xfecd876ab945320118a2,
       0xfecd876ba94532101921,
       0xfecd876ba94532011922,
       0xfedc786ab95432102491,
       0xfedc786ab95432012492,
       0xfedc786ba95432102511,
       0xfedc786ba95432012512,
       0xfedc876ab95432102891,
       0xfedc876ab95432012892,
       0xfedc876ba95432102911,
       0xfedc876ba95432012912] (by decide +kernel)
  · exact via ⟨0,6,[0,0,0,0,4,0,4,2,2,2,2,0,2,2,0,2]⟩
      [] (by decide +kernel)
  · exact via ⟨0,6,[0,0,1,1,4,2,4,0,0,2,2,0,2,2,0,2]⟩
      [] (by decide +kernel)
  · exact via ⟨0,8,[0,0,1,1,6,2,4,2,0,2,4,0,4,2,0,2]⟩
      [] (by decide +kernel)
  · exact via ⟨0,4,[0,0,0,0,1,1,1,1,0,2,2,2,1,1,0,2]⟩
      [] (by decide +kernel)
  · exact via ⟨0,5,[0,0,1,1,2,3,1,1,1,1,1,1,2,1,0,2]⟩
      [] (by decide +kernel)

theorem merge0768
    (h0032 : Frontier rows0032)
    (h0064 : Frontier rows0064)
    (h0288 : Frontier rows0288)
    (h0320 : Frontier rows0320)
    (h0384 : Frontier rows0384)
    (h0416 : Frontier rows0416)
    (h0704 : Frontier rows0704)
    (h0736 : Frontier rows0736) : Frontier rows0768 := by
  refine extend ?_ links0768
  unfold ext0768
  refine put (fetch h0032 9 rfl) ?_
  refine put (fetch h0064 1 rfl) ?_
  refine put (fetch h0064 5 rfl) ?_
  refine put (fetch h0064 8 rfl) ?_
  refine put (fetch h0064 9 rfl) ?_
  refine put (fetch h0288 13 rfl) ?_
  refine put (fetch h0320 12 rfl) ?_
  refine put (fetch h0320 20 rfl) ?_
  refine put (fetch h0320 23 rfl) ?_
  refine put (fetch h0320 25 rfl) ?_
  refine put (fetch h0320 31 rfl) ?_
  refine put (fetch h0384 12 rfl) ?_
  refine put (fetch h0384 18 rfl) ?_
  refine put (fetch h0384 24 rfl) ?_
  refine put (fetch h0384 29 rfl) ?_
  refine put (fetch h0416 6 rfl) ?_
  refine put (fetch h0416 14 rfl) ?_
  refine put (fetch h0416 19 rfl) ?_
  refine put (fetch h0416 23 rfl) ?_
  refine put (fetch h0704 9 rfl) ?_
  refine put (fetch h0704 10 rfl) ?_
  refine put (fetch h0704 11 rfl) ?_
  refine put (fetch h0704 12 rfl) ?_
  refine put (fetch h0704 13 rfl) ?_
  refine put (fetch h0704 14 rfl) ?_
  refine put (fetch h0704 15 rfl) ?_
  refine put (fetch h0704 16 rfl) ?_
  refine put (fetch h0704 17 rfl) ?_
  refine put (fetch h0704 23 rfl) ?_
  refine put (fetch h0704 24 rfl) ?_
  refine put (fetch h0704 28 rfl) ?_
  refine put (fetch h0736 0 rfl) ?_
  refine put (fetch h0736 18 rfl) ?_
  refine put (fetch h0736 19 rfl) ?_
  refine put (fetch h0736 22 rfl) ?_
  refine put (fetch h0736 23 rfl) ?_
  refine put (fetch h0736 24 rfl) ?_
  refine put (fetch h0736 25 rfl) ?_
  refine put (fetch h0736 26 rfl) ?_
  refine put (fetch h0736 27 rfl) ?_
  refine put (fetch h0736 28 rfl) ?_
  refine put (fetch h0736 29 rfl) ?_
  refine put (fetch h0736 30 rfl) ?_
  refine put (fetch h0736 31 rfl) ?_
  exact noItems

end Eight.Table
