module

public import Lemma040.EightTable

@[expose] public section

namespace Eight.Table
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 12000000

def ext1504 : List Pos := [⟨14,[15,23,225,801,1122,2104]⟩,
  ⟨14,[15,23,225,801,1122,2372,2104]⟩,
  ⟨4,[33184,33216,36352,61440,4737,8834,4868]⟩,
  ⟨4,[15,23,225,801,1122,6180]⟩,
  ⟨14,[15,23,225,801,1346,3108,120]⟩,
  ⟨14,[15,23,225,801,1346,6178,120]⟩,
  ⟨14,[15,23,225,801,3106,120]⟩,
  ⟨14,[15,51,197,785,1108,2340]⟩,
  ⟨14,[15,51,197,785,1108,2370,2596]⟩,
  ⟨14,[15,51,197,785,1108,2370,4184]⟩,
  ⟨14,[15,51,197,785,1108,2370,4388]⟩,
  ⟨14,[15,51,197,785,1112,6164,356]⟩,
  ⟨14,[15,51,197,785,1346,3092,408]⟩,
  ⟨14,[15,51,197,785,3092,344]⟩,
  ⟨14,[15,51,197,1793,308]⟩,
  ⟨14,[15,51,197,1793,338]⟩,
  ⟨14,[15,51,197,1793,344,2324]⟩,
  ⟨4,[35104,33216,36352,61440,4865,8800,10369]⟩,
  ⟨14,[15,51,197,1793,344,2340,4372]⟩,
  ⟨14,[15,51,197,1793,344,2340,4418]⟩,
  ⟨4,[32824,33216,36352,61440,4680,9288,17032]⟩,
  ⟨14,[15,51,197,1793,344,2340,4628]⟩,
  ⟨4,[15,51,197,1793,344,2340]⟩,
  ⟨14,[15,51,197,1793,344,2580,1124]⟩,
  ⟨14,[15,51,197,1793,344,2580,2370]⟩,
  ⟨4,[35104,33216,36352,61440,4865,8800,18497]⟩,
  ⟨14,[15,51,197,1793,344,2580,4372]⟩,
  ⟨4,[35104,33216,36352,61440,4865,8800,6210]⟩,
  ⟨14,[15,51,197,1793,344,2580,5140]⟩,
  ⟨4,[15,51,197,1793,344,2580]⟩,
  ⟨4,[15,51,197,1793,344]⟩,
  ⟨14,[15,51,197,1793,788]⟩,
  ⟨14,[15,51,197,1793,2324,338]⟩,
  ⟨14,[15,51,197,1793,2324,354]⟩,
  ⟨14,[15,51,197,1793,2324,450]⟩,
  ⟨14,[15,51,197,1793,2324,564]⟩,
  ⟨14,[15,51,197,1793,2324,594]⟩,
  ⟨14,[15,51,197,1793,2324,612]⟩,
  ⟨14,[15,51,197,1793,2324,804]⟩,
  ⟨14,[15,51,197,1793,2324,834]⟩,
  ⟨14,[15,51,197,1793,2324,1556]⟩,
  ⟨14,[15,51,197,1793,2324,1572]⟩,
  ⟨14,[15,51,197,1793,2324,2370]⟩]

theorem links1504 : Linked ext1504 rows1504 := by
  unfold rows1504
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, True.intro⟩
  · exact via ⟨0,7,[3,2,5,2,2,2,1,1,2,2,0,4,0,0,0,0]⟩
      [] (by decide +kernel)
  · exact via ⟨0,7,[5,3,3,1,2,2,2,2,2,2,2,0,0,0,0,0]⟩
      [] (by decide +kernel)
  · exact via ⟨0,7,[5,3,3,1,2,2,2,2,2,2,2,0,0,0,0,0]⟩
      [] (by decide +kernel)
  · exact via ⟨0,6,[4,2,3,1,1,1,2,2,2,2,2,0,0,0,0,0]⟩
      [] (by decide +kernel)
  · exact via ⟨0,6,[4,3,2,1,2,2,1,1,2,2,2,0,0,0,0,0]⟩
      [] (by decide +kernel)
  · exact via ⟨0,7,[5,3,3,1,2,2,2,2,2,2,2,0,0,0,0,0]⟩
      [] (by decide +kernel)
  · exact via ⟨0,6,[4,2,3,1,1,1,2,2,2,2,2,0,0,0,0,0]⟩
      [] (by decide +kernel)
  · exact via ⟨0,6,[4,2,3,1,1,1,2,2,2,2,2,0,0,0,0,0]⟩
      [] (by decide +kernel)
  · exact via ⟨0,5,[3,3,2,2,1,1,1,1,1,1,0,2,0,0,0,0]⟩
      [] (by decide +kernel)
  · exact via ⟨0,7,[3,2,5,2,2,2,1,1,2,0,2,4,0,0,0,0]⟩
      [] (by decide +kernel)
  · exact via ⟨0,8,[4,6,2,2,2,2,4,0,2,2,0,2,2,0,0,0]⟩
      [] (by decide +kernel)
  · exact via ⟨0,5,[3,3,2,2,1,1,1,1,1,1,0,1,1,0,0,0]⟩
      [] (by decide +kernel)
  · exact via ⟨0,5,[1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]⟩
      [0x24fedcba98547631200158,
       0xafedcba98765432100162,
       0x18fedc6ba2513790840164,
       0x1d43210ecda9675b8f0168,
       0x9fedcba98765432100192,
       0x23fedc8b945a13760201a2,
       0x8fedcba987654321001c2,
       0x8fedcba89547631200234,
       0x24fedcba89765432100258,
       0x9fedcba89547631200264,
       0x18fedc6b2a375198040292,
       0xafedcba89547631200294,
       0x1d43210edc67a958bf0298,
       0x23fedc8b49135a706202a4,
       0x7fedcba98765432100324,
       0x7fedcba89547631200382,
       0x14fedc859ba43176020452,
       0x14fedc85b931a470620454,
       0x2543210dcea9765b8f0458,
       0x6fedcba98765432100464,
       0x6fedcba89547631200492,
       0x5fedcba98765432100542,
       0x4fedcba98765432100582,
       0x5fedcba89547631200614,
       0x4fedcba89547631200624,
       0x10fedc1ba2984370650924,
       0x3fedcba98765432100982,
       0x3fedcba89547631200a24,
       0x10fedc1b2a439876050a82,
       0xdfedc24b398a170650c14,
       0x2fedcba98765432100c24,
       0xdfedc243ba19876050c42,
       0x2fedcba89547631200c82,
       0x1fedcba98765432101142,
       0xfedcba98765432101182,
       0x1fedcba89547631201214,
       0xfedcba89547631201224,
       0x1fecdba98765432102142,
       0xfecdba98765432102182,
       0x1fecdba89547631202214,
       0xfecdba89547631202224,
       0x1fcedba98765432104142,
       0xfcedba98765432104182,
       0x1fcedba89547631204214,
       0xfcedba89547631204224,
       0x1cfedba98765432108142,
       0xcfedba98765432108182,
       0x1cfedba89547631208214,
       0xcfedba89547631208224] (by decide +kernel)
  · exact via ⟨0,7,[3,2,5,2,2,2,1,1,4,0,0,2,2,0,0,0]⟩
      [] (by decide +kernel)
  · exact via ⟨0,6,[4,4,2,2,2,2,2,0,2,0,0,0,2,0,0,0]⟩
      [] (by decide +kernel)
  · exact via ⟨0,7,[5,3,3,1,2,2,2,2,2,2,2,0,0,0,0,0]⟩
      [] (by decide +kernel)
  · exact via ⟨0,7,[3,2,5,2,2,2,1,1,4,0,0,2,0,2,0,0]⟩
      [] (by decide +kernel)
  · exact via ⟨0,5,[1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]⟩
      [0x2fedcba98765432100158,
       0x24fedcba98764532100168,
       0x24fedbca98457631200198,
       0x1cfed9acb45813760201a2,
       0x1cfeda9cb41358706201a4,
       0x252108b54fe7dac96301a8,
       0x1bfed9bc58a43176020252,
       0x1bfedb9c5831a470620254,
       0x2c43201edca9765b8f0258,
       0x1fedcba98765432100264,
       0x1fedbca98547631200292,
       0x2bfeda7510b936c2840324,
       0x2bfed7a51036b9c8240382,
       0x1bfed9b5c8a43176020452,
       0x1bfedb95c831a470620454,
       0x2c43201deca9765b8f0458,
       0x1fedcb9a8765432100464,
       0x1fedbc9a8547631200492,
       0x2bfeda7150b936c2840524,
       0x2bfed7a15036b9c8240582,
       0x16feda2cb1984370650924,
       0x23fed71a9036b5c4280982,
       0x6fedcba98765432100a42,
       0x5fedcba98675432100a82,
       0x6fedcb9a8765432100c42,
       0x5fedcb9a8675432100c82,
       0x23fed17a90b536c2481124,
       0x16fed2acb1439876051182,
       0x6fedbca98547631201214,
       0x5fedbca98546731201224,
       0x6fedbc9a8547631201414,
       0x5fedbc9a8546731201424,
       0x13436e5baf1d2807c92114,
       0xfedcba98765432102124,
       0x134365ebaf281d0c792142,
       0xfedbca98547631202182,
       0x13463e5baf1d2807c94114,
       0xfdecba98765432104124,
       0x134635ebaf281d0c794142,
       0xfdebca98547631204182,
       0x13643e5baf1d2807c98114,
       0xdfecba98765432108124,
       0x136435ebaf281d0c798142,
       0xdfebca98547631208182] (by decide +kernel)
  · exact via ⟨0,6,[4,2,3,1,1,1,2,2,2,2,2,0,0,0,0,0]⟩
      [] (by decide +kernel)
  · exact via ⟨0,7,[5,3,3,1,2,2,2,2,2,2,2,0,0,0,0,0]⟩
      [] (by decide +kernel)
  · exact via ⟨0,5,[1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]⟩
      [0x1dfed95b81c370a4260152,
       0x2efedbca98765432100158,
       0x1dfed95b813c70a4260192,
       0x2efedbca98675432100198,
       0x1dfed59b18c370a4260252,
       0x2efedcba89765432100258,
       0x1dfed59b183c70a4260292,
       0x2efedcba89675432100298,
       0x1fedcba98765432100342,
       0x1fedcba98675432100382,
       0xfedcba98765432100452,
       0x30fedcb8a9765432100458,
       0xfedcba98675432100492,
       0x30fedcb8a9675432100498,
       0x9fedcba89547631200a42,
       0x9fedcba89457631200a82,
       0x9fedbca98547631201142,
       0x9fedbca98457631201182] (by decide +kernel)
  · exact via ⟨0,7,[5,3,3,1,2,2,2,2,2,2,2,0,0,0,0,0]⟩
      [] (by decide +kernel)
  · exact via ⟨0,6,[4,2,3,1,1,1,2,2,2,2,2,0,0,0,0,0]⟩
      [] (by decide +kernel)
  · exact via ⟨0,5,[1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]⟩
      [0x1fedcba98765432100162,
       0x2cfedcba98764532100168,
       0x1fedcba986754321001a2,
       0x2cfedcba986745321001a8,
       0x1fedbca89764532100252,
       0x2cfedbca89765432100258,
       0x1fedbca89674532100292,
       0x2cfedbca89675432100298,
       0xfedcba98765432100342,
       0xfedcba98675432100382,
       0xbfedcba89547631200a42,
       0xbfedcba89457631200a82,
       0xbfedbca98546731201142,
       0xbfedbca98456731201182] (by decide +kernel)
  · exact via ⟨0,5,[1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]⟩
      [0x38fedcba98765432100152,
       0x28fedcba98765432100158,
       0x39fedcba98765432100162,
       0x25fedc7ba2513690840164,
       0x2efedcba98764532100168,
       0x38fedcba98675432100192,
       0x28fedcba98675432100198,
       0x39fedcba986754321001a2,
       0x25fedc7ba21536908401a4,
       0x2efedcba986745321001a8,
       0x3afedcba987654321001c2,
       0x3bfedcba98765432100234,
       0x3cfedcba98765432100252,
       0x1ffedc9b5831a470620254,
       0x35fedcba89765432100258,
       0x3dfedcba98765432100264,
       0x3cfedcba98675432100292,
       0x1ffedc9b5813a470620294,
       0x35fedcba89675432100298,
       0x3dfedcba986754321002a4,
       0x3efedcba98765432100324,
       0x3ffedcba98765432100342,
       0x3ffedcba98675432100382,
       0x3bfedcb9a8765432100434,
       0x3cfedcb9a8765432100452,
       0x1ffedc95b831a470620454,
       0x35fedcb8a9765432100458,
       0x3dfedcb9a8765432100464,
       0x3cfedcb9a8675432100492,
       0x1ffedc95b813a470620494,
       0x35fedcb8a9675432100498,
       0x3dfedcb9a86754321004a4,
       0x3efedcb9a8765432100524,
       0x3ffedcb9a8765432100542,
       0x3ffedcb9a8675432100582,
       0x40fedcba98765432100614,
       0x41fedcba98765432100624,
       0x1efedc2ba1984370650924,
       0x42fedcba98765432100942,
       0x42fedcba98675432100982,
       0x18fedc2b4398a170650a14,
       0x17fedcba98765432100a24,
       0xbfedcba98765432100a42,
       0xbfedcba98675432100a82,
       0x18fedc24b398a170650c14,
       0x17fedcb9a8765432100c24,
       0xbfedcb9a8765432100c42,
       0xbfedcb9a8675432100c82,
       0x1bfed43cb298a170651114,
       0xafedcba98765432101124,
       0x6fedcba98765432101142,
       0x6fedcba98675432101182,
       0x3fedcba98765432101214,
       0xfedcba98765432101224,
       0x3fedcb9a8765432101414,
       0xfedcb9a8765432101424,
       0x1bfe4d3cb298a170652114,
       0xafecdba98765432102124,
       0x6fecdba98765432102142,
       0x6fecdba98675432102182,
       0x3fecdba98765432102214,
       0xfecdba98765432102224,
       0x3fecdb9a8765432102414,
       0xfecdb9a8765432102424,
       0x1bf4ed3cb298a170654114,
       0xafcedba98765432104124,
       0x6fcedba98765432104142,
       0x6fcedba98675432104182,
       0x3fcedba98765432104214,
       0xfcedba98765432104224,
       0x3fcedb9a8765432104414,
       0xfcedb9a8765432104424,
       0x1b4fed3cb298a170658114,
       0xacfedba98765432108124,
       0x6cfedba98765432108142,
       0x6cfedba98675432108182,
       0x3cfedba98765432108214,
       0xcfedba98765432108224,
       0x3cfedb9a8765432108414,
       0xcfedb9a8765432108424] (by decide +kernel)
  · exact via ⟨0,5,[1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]⟩
      [0x27fedcba98765432100134,
       0x28fedcba98765432100152,
       0x28fedcba98547631200154,
       0x37fedcba98765432100158,
       0x28fedcba98764532100162,
       0x28fedcba98546731200164,
       0x37fedcba98764532100168,
       0x28fedcba98675432100192,
       0x28fedcba98457631200194,
       0x37fedcba98675432100198,
       0x28fedcba986745321001a2,
       0x28fedcba984567312001a4,
       0x37fedcba986745321001a8,
       0x27fedcba985476312001c2,
       0x27fedcba89765432100234,
       0x28fedcba89765432100252,
       0x28fedcba89547631200254,
       0x37fedcba89765432100258,
       0x28fedcba89764532100262,
       0x28fedcba89546731200264,
       0x37fedcba89764532100268,
       0x28fedcba89675432100292,
       0x28fedcba89457631200294,
       0x37fedcba89675432100298,
       0x28fedcba896745321002a2,
       0x28fedcba894567312002a4,
       0x37fedcba896745321002a8,
       0x27fedcba895476312002c2,
       0x38fedcba98765432100314,
       0x38fedcba98764532100324,
       0x38fedcba98547631200342,
       0x38fedcba98457631200382,
       0x27fedcb8a9765432100434,
       0x28fedcb8a9765432100452,
       0x28fedcb8a9547631200454,
       0x37fedcb8a9765432100458,
       0x28fedcb8a9764532100462,
       0x28fedcb8a9546731200464,
       0x37fedcb8a9764532100468,
       0x28fedcb8a9675432100492,
       0x28fedcb8a9457631200494,
       0x37fedcb8a9675432100498,
       0x28fedcb8a96745321004a2,
       0x28fedcb8a94567312004a4,
       0x37fedcb8a96745321004a8,
       0x27fedcb8a95476312004c2,
       0x38fedcb9a8765432100514,
       0x38fedcb9a8764532100524,
       0x38fedcb9a8547631200542,
       0x38fedcb9a8457631200582,
       0x38fedcb98a765432100614,
       0x38fedcb98a764532100624,
       0x38fedcb98a547631200642,
       0x38fedcb98a457631200682,
       0xfedcba98765432100914,
       0xfedcba98764532100924,
       0xfedcba98547631200942,
       0xfedcba98457631200982,
       0xfedcba89765432100a14,
       0xfedcba89764532100a24,
       0xfedcba89547631200a42,
       0xfedcba89457631200a82,
       0xfedcb8a9765432100c14,
       0xfedcb8a9764532100c24,
       0xfedcb8a9547631200c42,
       0xfedcb8a9457631200c82,
       0xfedbca98765432101114,
       0xfedbca98764532101124,
       0xfedbca98547631201142,
       0xfedbca98457631201182,
       0xfedbca89765432101214,
       0xfedbca89764532101224,
       0xfedbca89547631201242,
       0xfedbca89457631201282,
       0xfedbc8a9765432101414,
       0xfedbc8a9764532101424,
       0xfedbc8a9547631201442,
       0xfedbc8a9457631201482,
       0xfebdca98765432102114,
       0xfebdca98764532102124,
       0xfebdca98547631202142,
       0xfebdca98457631202182,
       0xfebdca89765432102214,
       0xfebdca89764532102224,
       0xfebdca89547631202242,
       0xfebdca89457631202282,
       0xfebdc8a9765432102414,
       0xfebdc8a9764532102424,
       0xfebdc8a9547631202442,
       0xfebdc8a9457631202482,
       0xfbedca98765432104114,
       0xfbedca98764532104124,
       0xfbedca98547631204142,
       0xfbedca98457631204182,
       0xfbedca89765432104214,
       0xfbedca89764532104224,
       0xfbedca89547631204242,
       0xfbedca89457631204282,
       0xfbedc8a9765432104414,
       0xfbedc8a9764532104424,
       0xfbedc8a9547631204442,
       0xfbedc8a9457631204482,
       0xbfedca98765432108114,
       0xbfedca98764532108124,
       0xbfedca98547631208142,
       0xbfedca98457631208182,
       0xbfedca89765432108214,
       0xbfedca89764532108224,
       0xbfedca89547631208242,
       0xbfedca89457631208282,
       0xbfedc8a9765432108414,
       0xbfedc8a9764532108424,
       0xbfedc8a9547631208442,
       0xbfedc8a9457631208482] (by decide +kernel)
  · exact via ⟨0,6,[4,3,2,1,2,2,1,1,2,1,1,1,1,0,0,0]⟩
      [] (by decide +kernel)
  · exact via ⟨0,7,[5,3,3,1,2,2,2,2,2,1,1,1,1,0,0,0]⟩
      [] (by decide +kernel)
  · exact via ⟨0,6,[4,3,2,1,2,2,1,1,2,1,1,1,1,0,0,0]⟩
      [] (by decide +kernel)
  · exact via ⟨0,6,[4,2,3,1,1,1,2,2,2,1,1,1,1,0,0,0]⟩
      [] (by decide +kernel)
  · exact via ⟨0,6,[4,2,3,1,1,1,2,2,2,1,1,1,1,0,0,0]⟩
      [] (by decide +kernel)
  · exact via ⟨0,7,[5,3,4,2,1,1,2,2,2,1,1,1,1,0,0,0]⟩
      [] (by decide +kernel)

theorem merge1504
    (h0288 : Frontier rows0288)
    (h0320 : Frontier rows0320)
    (h0352 : Frontier rows0352)
    (h0416 : Frontier rows0416)
    (h1088 : Frontier rows1088)
    (h1184 : Frontier rows1184)
    (h1376 : Frontier rows1376)
    (h1408 : Frontier rows1408)
    (h1440 : Frontier rows1440)
    (h1472 : Frontier rows1472) : Frontier rows1504 := by
  refine extend ?_ links1504
  unfold ext1504
  refine put (fetch h0288 15 rfl) ?_
  refine put (fetch h0320 8 rfl) ?_
  refine put (fetch h0320 23 rfl) ?_
  refine put (fetch h0352 0 rfl) ?_
  refine put (fetch h0416 7 rfl) ?_
  refine put (fetch h0416 16 rfl) ?_
  refine put (fetch h0416 21 rfl) ?_
  refine put (fetch h1088 15 rfl) ?_
  refine put (fetch h1088 26 rfl) ?_
  refine put (fetch h1088 27 rfl) ?_
  refine put (fetch h1088 28 rfl) ?_
  refine put (fetch h1184 4 rfl) ?_
  refine put (fetch h1184 20 rfl) ?_
  refine put (fetch h1184 29 rfl) ?_
  refine put (fetch h1376 14 rfl) ?_
  refine put (fetch h1376 15 rfl) ?_
  refine put (fetch h1408 0 rfl) ?_
  refine put (fetch h1440 3 rfl) ?_
  refine put (fetch h1440 4 rfl) ?_
  refine put (fetch h1440 5 rfl) ?_
  refine put (fetch h1440 12 rfl) ?_
  refine put (fetch h1440 13 rfl) ?_
  refine put (fetch h1440 14 rfl) ?_
  refine put (fetch h1440 27 rfl) ?_
  refine put (fetch h1472 0 rfl) ?_
  refine put (fetch h1472 9 rfl) ?_
  refine put (fetch h1472 10 rfl) ?_
  refine put (fetch h1472 16 rfl) ?_
  refine put (fetch h1472 17 rfl) ?_
  refine put (fetch h1472 18 rfl) ?_
  refine put (fetch h1472 19 rfl) ?_
  refine put (fetch h1472 20 rfl) ?_
  refine put (fetch h1472 21 rfl) ?_
  refine put (fetch h1472 22 rfl) ?_
  refine put (fetch h1472 23 rfl) ?_
  refine put (fetch h1472 24 rfl) ?_
  refine put (fetch h1472 25 rfl) ?_
  refine put (fetch h1472 26 rfl) ?_
  refine put (fetch h1472 27 rfl) ?_
  refine put (fetch h1472 28 rfl) ?_
  refine put (fetch h1472 29 rfl) ?_
  refine put (fetch h1472 30 rfl) ?_
  refine put (fetch h1472 31 rfl) ?_
  exact noItems

end Eight.Table
