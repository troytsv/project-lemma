module

public import Lemma040.EightTable

@[expose] public section

namespace Eight.Table
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 12000000

def ext1216 : List Pos := [⟨9,[15,23,225,801,3137,12545,21505]⟩,
  ⟨14,[15,51,197,785,216]⟩,
  ⟨14,[15,51,197,785,340]⟩,
  ⟨14,[15,51,197,785,344]⟩,
  ⟨14,[15,51,197,785,360]⟩,
  ⟨14,[15,51,197,785,450]⟩,
  ⟨4,[15,51,197,785,1108]⟩,
  ⟨4,[15,51,197,785,1112]⟩,
  ⟨4,[15,51,197,785,1346]⟩,
  ⟨4,[15,51,197,785,3092]⟩]

theorem links1216 : Linked ext1216 rows1216 := by
  unfold rows1216
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, True.intro⟩
  · exact via ⟨0,5,[1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]⟩
      [0x1fedcba987654321000d8,
       0x2fedcba98765432100154,
       0x3fedcba98765432100158,
       0x3fedcba76983254100164,
       0x4fedcba98765432100168,
       0x2fedcba98675432100194,
       0x3fedcba98675432100198,
       0x3fedcba768932541001a4,
       0x4fedcba986754321001a8,
       0x5fedcba987654321001c2,
       0x2fedcba89765432100254,
       0x3fedcba89765432100258,
       0x3fedcba67983254100264,
       0x4fedcba89765432100268,
       0x2fedcba89675432100294,
       0x3fedcba89675432100298,
       0x3fedcba678932541002a4,
       0x4fedcba896754321002a8,
       0x5fedcba897654321002c2,
       0x1fedcba76983254100324,
       0x5fedcba76983254100342,
       0x5fedcba76893254100382,
       0x6fedcba98765432100454,
       0x7fedcba98765432100458,
       0x6fedcba98675432100494,
       0x7fedcba98675432100498,
       0x6fedcba76983254100514,
       0x7fedcba76983254100524,
       0x8fedcba98765432100542,
       0x8fedcba98675432100582,
       0x6fedcba67983254100614,
       0x7fedcba67983254100624,
       0x8fedcba89765432100642,
       0x8fedcba89675432100682,
       0x6fedcab98765432100854,
       0x7fedcab98765432100858,
       0x6fedcab98675432100894,
       0x7fedcab98675432100898,
       0x6fedcab76983254100914,
       0x7fedcab76983254100924,
       0x8fedcab98765432100942,
       0x8fedcab98675432100982,
       0x6fedcab67983254100a14,
       0x7fedcab67983254100a24,
       0x8fedcab89765432100a42,
       0x8fedcab89675432100a82,
       0x9fedcba98765432100c14,
       0x6fedacb98765432101054,
       0x7fedacb98765432101058,
       0x6fedacb98675432101094,
       0x7fedacb98675432101098,
       0x6fedacb76983254101114,
       0x7fedacb76983254101124,
       0x8fedacb98765432101142,
       0x8fedacb98675432101182,
       0x6fedacb67983254101214,
       0x7fedacb67983254101224,
       0x8fedacb89765432101242,
       0x8fedacb89675432101282,
       0x9fedbca98765432101414,
       0x9fedbac98765432101814,
       0x6feadcb98765432102054,
       0x7feadcb98765432102058,
       0x6feadcb98675432102094,
       0x7feadcb98675432102098,
       0x6feadcb76983254102114,
       0x7feadcb76983254102124,
       0x8feadcb98765432102142,
       0x8feadcb98675432102182,
       0x6feadcb67983254102214,
       0x7feadcb67983254102224,
       0x8feadcb89765432102242,
       0x8feadcb89675432102282,
       0x9febdca98765432102414,
       0x9febdac98765432102814,
       0x9febadc98765432103014,
       0x6faedcb98765432104054,
       0x7faedcb98765432104058,
       0x6faedcb98675432104094,
       0x7faedcb98675432104098,
       0x6faedcb76983254104114,
       0x7faedcb76983254104124,
       0x8faedcb98765432104142,
       0x8faedcb98675432104182,
       0x6faedcb67983254104214,
       0x7faedcb67983254104224,
       0x8faedcb89765432104242,
       0x8faedcb89675432104282,
       0x9fbedca98765432104414,
       0x9fbedac98765432104814,
       0x9fbeadc98765432105014,
       0x9fbaedc98765432106014,
       0x6afedcb98765432108054,
       0x7afedcb98765432108058,
       0x6afedcb98675432108094,
       0x7afedcb98675432108098,
       0x6afedcb76983254108114,
       0x7afedcb76983254108124,
       0x8afedcb98765432108142,
       0x8afedcb98675432108182,
       0x6afedcb67983254108214,
       0x7afedcb67983254108224,
       0x8afedcb89765432108242,
       0x8afedcb89675432108282,
       0x9bfedca98765432108414,
       0x9bfedac98765432108814,
       0x9bfeadc98765432109014,
       0x9bfaedc9876543210a014,
       0x9bafedc9876543210c014] (by decide +kernel)
  · exact via ⟨0,8,[6,4,4,2,3,2,3,2,2,1,1,0,0,0,0,0]⟩
      [] (by decide +kernel)
  · exact via ⟨0,8,[6,4,4,2,3,2,3,2,2,1,1,0,0,0,0,0]⟩
      [] (by decide +kernel)
  · exact via ⟨0,8,[6,4,3,2,4,2,2,1,3,2,1,0,0,0,0,0]⟩
      [] (by decide +kernel)
  · exact via ⟨0,5,[1,0,0,0,0,2,1,3,1,2,2,1,1,1,0,3]⟩
      [] (by decide +kernel)
  · exact via ⟨0,6,[2,0,0,0,0,2,2,4,0,2,2,2,0,2,0,4]⟩
      [] (by decide +kernel)
  · exact via ⟨0,4,[1,1,0,0,0,1,1,1,0,1,1,2,1,1,1,2]⟩
      [] (by decide +kernel)
  · exact via ⟨0,4,[2,0,0,0,0,1,1,2,1,1,1,1,0,1,1,2]⟩
      [] (by decide +kernel)
  · exact via ⟨1,1,[6,0,0,0,0,0,0,0,0,0,0,0,6,6,0,0]⟩
      [0x3fedcba98765432101580,
       0x3febadc76985432101640,
       0x2fedcba98765432102821,
       0x1fedcba98765432102822,
       0x1fedcba98765431202824,
       0x1fedcba98765413202828,
       0x1fedcba98765143202830,
       0xfedcba98765432104181,
       0xfebadc76985432104241] (by decide +kernel)
  · exact via ⟨0,6,[4,4,2,2,2,2,2,0,0,2,0,2,0,0,0,0]⟩
      [] (by decide +kernel)
  · exact via ⟨0,5,[1,1,0,0,0,0,1,2,0,1,3,2,1,2,2,2]⟩
      [] (by decide +kernel)
  · exact via ⟨0,5,[1,1,1,0,0,1,0,2,1,1,2,1,1,4,1,2]⟩
      [] (by decide +kernel)
  · exact via ⟨1,1,[0,0,0,0,0,0,0,6,0,0,0,0,6,6,0,6]⟩
      [] (by decide +kernel)
  · exact via ⟨1,1,[0,3,0,0,0,0,3,0,0,0,0,0,3,0,0,3]⟩
      [0x2fedcba98765432101640,
       0x1fedcba98765432102824,
       0x1fedcba98765423102828,
       0x1fedcba98765243102830,
       0x1fb76ea95dc8432104184,
       0x1fb76ea95dc8423104188,
       0x1fb76ea95dc8243104190,
       0xfedcba9876534210282c,
       0xfedcba98765432102834,
       0xfedcba98765423102838,
       0xfb76ea95dc834210418c,
       0xfb76ea95dc8432104194,
       0xfb76ea95dc8423104198] (by decide +kernel)
  · exact via ⟨0,4,[2,1,1,1,1,0,2,1,1,1,1,1,1,0,0,0]⟩
      [] (by decide +kernel)
  · exact via ⟨0,5,[1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]⟩
      [0xcfedcba987654321001a8,
       0xbfedcba98765432100268,
       0xbfedcb9a8547631200498,
       0x64321058967cdabef0924,
       0x643210859cd67aebf0982,
       0x5fedcba98765432100a42,
       0x5fedcb9a8547631200c14,
       0x143210859cd67aebf1058,
       0xfedcba98765432101242,
       0xfedcb9a8547631201414,
       0x143120859cd67aebf2058,
       0xfecdba98765432102242,
       0xfecdb9a8547631202414,
       0x141320859cd67aebf4058,
       0xfcedba98765432104242,
       0xfcedb9a8547631204414,
       0x114320859cd67aebf8058,
       0xcfedba98765432108242,
       0xcfedb9a8547631208414] (by decide +kernel)
  · exact via ⟨0,5,[1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]⟩
      [0xefedcba987654321001a8,
       0xefedcba76983254100268,
       0xefedcb7a6329851400498,
       0xefedcb732a65198400624,
       0xefedcb37251a694800682,
       0xfedcba98765432100858,
       0xfedcba76983254100924,
       0xfedcb7a6329851400982,
       0xfedcb732a65198400a42,
       0xfedcb37251a694800c14,
       0xfedbca98765432101058,
       0xfedbca76983254101124,
       0xfedbc7a6329851401182,
       0xfedbc732a65198401242,
       0xfedbc37251a694801414,
       0xfebdca98765432102058,
       0xfebdca76983254102124,
       0xfebdc7a6329851402182,
       0xfebdc732a65198402242,
       0xfebdc37251a694802414,
       0xfbedca98765432104058,
       0xfbedca76983254104124,
       0xfbedc7a6329851404182,
       0xfbedc732a65198404242,
       0xfbedc37251a694804414,
       0xbfedca98765432108058,
       0xbfedca76983254108124,
       0xbfedc7a6329851408182,
       0xbfedc732a65198408242,
       0xbfedc37251a694808414] (by decide +kernel)
  · exact via ⟨0,6,[4,2,2,1,2,1,2,1,2,1,1,1,1,1,0,0]⟩
      [] (by decide +kernel)
  · exact via ⟨0,7,[3,2,2,1,2,1,2,1,2,1,1,2,1,1,1,1]⟩
      [] (by decide +kernel)
  · exact via ⟨0,0,[]⟩
      [0xfedcba98765432100000] (by decide +kernel)
  · exact via ⟨0,0,[]⟩
      [0x2fedcba98765432100000,
       0x14f4321edcba9876505801,
       0x14f4231edcba9876506801,
       0x14f4213edcba9876507001,
       0x144f321edcba9876509801,
       0x144f231edcba987650a801,
       0x144f213edcba987650b001,
       0xfedcba9876543210c801,
       0xfedbca9876543210d001,
       0xfebdca9876543210e001] (by decide +kernel)
  · exact via ⟨0,0,[]⟩
      [0x4fedcba98765432100000,
       0xfedcba98765432103801,
       0xfdecba98765432105801,
       0xfdceba98765432106801,
       0xfdcbea98765432107001,
       0xdfecba98765432109801,
       0xdfceba9876543210a801,
       0xdfcbea9876543210b001,
       0xdcfeba9876543210c801,
       0xdcfbea9876543210d001,
       0xdcbfea9876543210e001] (by decide +kernel)
  · exact via ⟨0,7,[5,3,3,2,3,1,2,1,2,2,1,1,0,0,0,0]⟩
      [] (by decide +kernel)
  · exact via ⟨0,8,[6,4,3,2,4,2,2,1,2,2,1,1,0,0,0,0]⟩
      [] (by decide +kernel)
  · exact via ⟨0,6,[4,2,2,1,3,1,2,1,2,2,1,1,0,0,0,0]⟩
      [] (by decide +kernel)
  · exact via ⟨0,7,[5,2,2,1,3,1,3,1,2,2,2,2,0,0,0,0]⟩
      [] (by decide +kernel)
  · exact via ⟨0,8,[6,3,2,1,4,2,3,1,2,2,2,2,0,0,0,0]⟩
      [] (by decide +kernel)
  · exact via ⟨0,8,[6,4,3,2,4,2,2,1,2,2,1,1,0,0,0,0]⟩
      [] (by decide +kernel)
  · exact via ⟨0,6,[4,2,2,1,3,1,2,1,2,2,1,1,0,0,0,0]⟩
      [] (by decide +kernel)
  · exact via ⟨0,7,[5,2,2,1,3,1,3,1,2,2,2,2,0,0,0,0]⟩
      [] (by decide +kernel)
  · exact via ⟨0,6,[4,4,2,2,2,2,2,0,2,0,0,0,2,0,0,0]⟩
      [] (by decide +kernel)
  · exact via ⟨0,7,[1,1,0,0,2,2,2,0,2,3,1,5,2,0,2,3]⟩
      [] (by decide +kernel)

theorem merge1216
    (h0544 : Frontier rows0544)
    (h1056 : Frontier rows1056)
    (h1120 : Frontier rows1120)
    (h1184 : Frontier rows1184) : Frontier rows1216 := by
  refine extend ?_ links1216
  unfold ext1216
  refine put (fetch h0544 3 rfl) ?_
  refine put (fetch h1056 13 rfl) ?_
  refine put (fetch h1056 14 rfl) ?_
  refine put (fetch h1056 15 rfl) ?_
  refine put (fetch h1056 16 rfl) ?_
  refine put (fetch h1056 17 rfl) ?_
  refine put (fetch h1120 1 rfl) ?_
  refine put (fetch h1184 6 rfl) ?_
  refine put (fetch h1184 27 rfl) ?_
  refine put (fetch h1184 31 rfl) ?_
  exact noItems

end Eight.Table
