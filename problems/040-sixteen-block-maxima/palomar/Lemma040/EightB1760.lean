module

public import Lemma040.EightTable

@[expose] public section

namespace Eight.Table
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 12000000

def ext1760 : List Pos := [⟨14,[33600,33664,52224,61440,16643,5633,10753,16577]⟩,
  ⟨14,[15,23,225,801,1346,3108,1080]⟩,
  ⟨14,[15,23,225,801,3106,1080]⟩,
  ⟨4,[15,23,225,801,3106,5156]⟩,
  ⟨4,[15,51,197,337,1556,6164]⟩,
  ⟨14,[15,51,197,785,1108,2136]⟩,
  ⟨14,[15,51,197,785,1108,2370,4674]⟩,
  ⟨4,[15,51,197,785,1108,6164]⟩,
  ⟨14,[15,51,197,785,1112,1410,3092]⟩,
  ⟨14,[15,51,197,785,1112,2200]⟩,
  ⟨14,[15,51,197,785,1112,2370,4674]⟩,
  ⟨14,[15,51,197,785,1112,3092]⟩,
  ⟨14,[15,51,197,785,1346,2434]⟩,
  ⟨4,[15,51,197,785,3092,12308]⟩,
  ⟨14,[15,51,197,1793,344,2580,1076]⟩,
  ⟨14,[15,51,197,1793,344,2580,5140]⟩,
  ⟨14,[15,51,197,1793,2324,564]⟩,
  ⟨14,[15,51,197,1793,2324,804]⟩,
  ⟨14,[15,51,197,1793,2324,1556]⟩,
  ⟨14,[15,51,197,1793,2324,2596]⟩,
  ⟨14,[15,51,197,1793,2324,2626,3108]⟩,
  ⟨14,[15,51,197,1793,2324,4418,8484]⟩,
  ⟨14,[15,51,197,1793,2324,4628,1106]⟩,
  ⟨4,[15,51,197,1793,2324,4628]⟩,
  ⟨14,[15,51,449,1601,660,90]⟩,
  ⟨14,[15,51,449,1601,660,92]⟩,
  ⟨14,[15,51,449,1601,660,108]⟩,
  ⟨14,[15,51,449,1601,660,202]⟩,
  ⟨14,[15,51,449,1601,660,216]⟩,
  ⟨14,[15,51,449,1601,660,232]⟩,
  ⟨14,[15,51,449,1601,660,340]⟩,
  ⟨14,[15,51,449,1601,660,344]⟩,
  ⟨14,[15,51,449,1601,660,664]⟩,
  ⟨14,[15,51,449,1601,660,680]⟩,
  ⟨14,[15,51,449,1601,660,792]⟩,
  ⟨14,[15,51,449,1601,660,808]⟩,
  ⟨14,[15,51,449,1601,660,2118]⟩,
  ⟨14,[15,51,449,1601,660,2132]⟩,
  ⟨14,[15,51,449,1601,660,2136,2148]⟩,
  ⟨14,[15,51,449,1601,660,2136,2690]⟩,
  ⟨14,[33376,33664,52224,61440,5633,9376,16673,10753]⟩,
  ⟨4,[33376,33664,52224,61440,5633,9376,16673]⟩,
  ⟨14,[15,51,449,1601,660,2136,4166]⟩,
  ⟨4,[33072,33216,36352,61440,4865,9473,8784]⟩,
  ⟨4,[15,51,449,1601,660,2136]⟩]

theorem links1760 : Linked ext1760 rows1760 := by
  unfold rows1760
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, True.intro⟩
  · exact via ⟨0,5,[1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]⟩
      [0x18fedcba9876543210005a,
       0x19fedcba9876543210005c,
       0x18fedcba98763254100066,
       0x1afedcba9876543210006c,
       0x19fedcba98763254100074,
       0x1afedcba98763254100078,
       0x1bfedcba987654321000ca,
       0x1cfedcba987654321000d8,
       0x1bfedcba987632541000e2,
       0x1cfedcba987632541000e4,
       0x1dfedcba987654321000e8,
       0x1bfedcb54321a987600146,
       0x1bfedcb5432187a9600152,
       0x1efedcba98765432100154,
       0x1ffedcba98765432100158,
       0x1ffedcba98763254100164,
       0x1bfedcb87a96543210024a,
       0x1cfedcb87a965432100258,
       0x1bfedcb87a963254100262,
       0x1cfedcb87a963254100264,
       0x1dfedcb87a965432100268,
       0x1efedcb54321a98760028a,
       0x20fedcba98765432100298,
       0x1efedcb5432187a96002a2,
       0x20fedcba987632541002a4,
       0x21fedcba987654321002a8,
       0x1cfedcb54321a987600306,
       0x1ffedcb54321a98760030a,
       0x1cfedcb5432187a9600312,
       0x20fedcb54321a987600314,
       0x22fedcba98765432100318,
       0x1ffedcb5432187a9600322,
       0x22fedcba98763254100324,
       0x23fedcba98765432100328,
       0x18fedcb54321a987600342,
       0x19fedcb54321a987600382,
       0x1bfedcb32541a987600446,
       0x1bfedcb3254187a9600452,
       0x1efedcb87a965432100454,
       0x1ffedcb87a965432100458,
       0x1ffedcb87a963254100464,
       0x1cfedcb32541a987600486,
       0x1ffedcb32541a98760048a,
       0x1cfedcb3254187a9600492,
       0x20fedcb32541a987600494,
       0x22fedcb87a965432100498,
       0x1ffedcb3254187a96004a2,
       0x22fedcb87a9632541004a4,
       0x23fedcb87a9654321004a8,
       0x18fedcb32541a9876004c2,
       0x1dfedcb54321a987600506,
       0x1dfedcb5432187a9600512,
       0x21fedcb54321a987600514,
       0x23fedcb54321a987600518,
       0x23fedcb5432187a9600524,
       0x1afedcb54321a987600582,
       0x19fedcb32541a987600682,
       0x1afedcb32541a987600702,
       0x24fedcba98765432100846,
       0x24fedcba98763254100852,
       0x25fedcba98765432100854,
       0x2cfedcba98765432100858,
       0x2cfedcba98763254100864,
       0x24fedcb54321a9876008c2,
       0x24fedcb32541a987600a42,
       0x25fedcb54321a987600a82,
       0x2cfedcb54321a987600b02,
       0x2cfedcb32541a987600c82,
       0x24fedbca98765432101046,
       0x24fedbca98763254101052,
       0x25fedbca98765432101054,
       0x2cfedbca98765432101058,
       0x2cfedbca98763254101064,
       0x24fedbc54321a9876010c2,
       0x24fedbc32541a987601242,
       0x25fedbc54321a987601282,
       0x2cfedbc54321a987601302,
       0x2cfedbc32541a987601482,
       0x24febdca98765432102046,
       0x24febdca98763254102052,
       0x25febdca98765432102054,
       0x2cfebdca98765432102058,
       0x2cfebdca98763254102064,
       0x24febdc54321a9876020c2,
       0x24febdc32541a987602242,
       0x25febdc54321a987602282,
       0x2cfebdc54321a987602302,
       0x2cfebdc32541a987602482,
       0x24fbedca98765432104046,
       0x24fbedca98763254104052,
       0x25fbedca98765432104054,
       0x2cfbedca98765432104058,
       0x2cfbedca98763254104064,
       0x24fbedc54321a9876040c2,
       0x24fbedc32541a987604242,
       0x25fbedc54321a987604282,
       0x2cfbedc54321a987604302,
       0x2cfbedc32541a987604482,
       0x24bfedca98765432108046,
       0x24bfedca98763254108052,
       0x25bfedca98765432108054,
       0x2cbfedca98765432108058,
       0x2cbfedca98763254108064,
       0x24bfedc54321a9876080c2,
       0x24bfedc32541a987608242,
       0x25bfedc54321a987608282,
       0x2cbfedc54321a987608302,
       0x2cbfedc32541a987608482] (by decide +kernel)
  · exact via ⟨0,6,[4,4,2,2,2,2,2,1,1,1,1,0,0,0,0,0]⟩
      [] (by decide +kernel)
  · exact via ⟨0,6,[4,4,2,2,2,2,2,1,1,1,1,0,0,0,0,0]⟩
      [] (by decide +kernel)
  · exact via ⟨0,6,[4,4,4,2,2,2,2,0,0,0,0,2,0,0,0,0]⟩
      [] (by decide +kernel)
  · exact via ⟨0,5,[1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]⟩
      [0xafeda7c9b865432010292,
       0xafed53c9b81a470260294,
       0x1afed73c9b82a6501402a4,
       0xafeda7c98b65432010312,
       0xafed53c98b1a470260314,
       0x1afed73c98b2a650140324,
       0xafeda79cb865432010492,
       0xafed539cb81a470260494,
       0x1afed739cb82a6501404a4,
       0xafeda79c8b65432010512,
       0xafed539c8b1a470260514,
       0x1afed739c8b2a650140524,
       0x1afeda5c9b847631021282,
       0x1afeda5c98b47631021302,
       0x1afeda59cb847631021482,
       0x1afeda59c8b47631021502] (by decide +kernel)
  · exact via ⟨0,5,[1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]⟩
      [0xffeda7c9b865432010292,
       0x2ffedbca98765432100294,
       0xffeda7c98b65432010312,
       0x2ffedbca97865432100314,
       0xffeda79cb865432010492,
       0x2ffedbc9a8765432100494,
       0xffeda79c8b65432010512,
       0x2ffedbc9a7865432100514,
       0x14fed85cab947631021282,
       0x14fed85ca9b47631021302,
       0x14fed85acb947631021482,
       0x14fed85ac9b47631021502] (by decide +kernel)
  · exact via ⟨0,5,[1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]⟩
      [0x4fedcba98765432100074,
       0x3fedcba98765432100078,
       0xbfedc798510b3a26400d4,
       0x17fedca76310b4598200d8,
       0xbfedc7985103ba26400e4,
       0x17fedca763104b598200e8,
       0xbfedc798150b3a2640154,
       0x17fedca76130b459820158,
       0xbfedc7981503ba2640164,
       0x17fedca761304b59820168,
       0xbfedc751980b3a2640254,
       0x17fedca31760b459820258,
       0xbfedc7519803ba2640264,
       0x17fedca317604b59820268,
       0x12fedc9b7a683254010292,
       0x2afedcba98765432100294,
       0x12fedc9b7a6823540102a2,
       0x2afedcba987645321002a4,
       0x12fedc9b76a83254010312,
       0x2afedcba97865432100314,
       0x12fedc9b76a82354010322,
       0x2afedcba97864532100324,
       0x18fedc5b8a947631020382,
       0xbfedc715980b3a2640454,
       0x17fedca13760b459820458,
       0xbfedc7159803ba2640464,
       0x17fedca137604b59820468,
       0x12fedc97ba683254010492,
       0x2afedcb9a8765432100494,
       0x12fedc97ba6823540104a2,
       0x2afedcb9a87645321004a4,
       0x12fedc97b6a83254010512,
       0x2afedcb9a7865432100514,
       0x12fedc97b6a82354010522,
       0x2afedcb9a7864532100524,
       0x18fedc58ba947631020582,
       0x18fedc5a9b847631020682,
       0x18fedc5a98b47631020702,
       0x2fedcba98765432100858,
       0x2fedcba98764532100868,
       0xffedc2b7a639851040a82,
       0xffedc2b76a39851040b02,
       0xffedc27ba639851040c82,
       0xffedc27b6a39851040d02,
       0xafed85cba947631021052,
       0x1fedcba98765432101054,
       0xfedcba98765432101058,
       0xafed85cba946731021062,
       0x1fedcba98764532101064,
       0xfedcba98764532101068,
       0xdfed73cba6298510410c2,
       0xdfed73cb6a29851041142,
       0xdfed73a6cb29851041242,
       0x1dfeda5c9b847631021282,
       0x1dfeda5c98b47631021302,
       0xdfed736acb29851041442,
       0x1dfeda59cb847631021482,
       0x1dfeda59c8b47631021502,
       0xafe8d5cba947631022052,
       0x1fecdba98765432102054,
       0xfecdba98765432102058,
       0xafe8d5cba946731022062,
       0x1fecdba98764532102064,
       0xfecdba98764532102068,
       0xdfe7d3cba6298510420c2,
       0xdfe7d3cb6a29851042142,
       0xdfe7d3a6cb29851042242,
       0x1dfead5c9b847631022282,
       0x1dfead5c98b47631022302,
       0xdfe7d36acb29851042442,
       0x1dfead59cb847631022482,
       0x1dfead59c8b47631022502,
       0x13fe985dcba47631023042,
       0xaf8ed5cba947631024052,
       0x1fcedba98765432104054,
       0xfcedba98765432104058,
       0xaf8ed5cba946731024062,
       0x1fcedba98764532104064,
       0xfcedba98764532104068,
       0xdf7ed3cba6298510440c2,
       0xdf7ed3cb6a29851044142,
       0xdf7ed3a6cb29851044242,
       0x1dfaed5c9b847631024282,
       0x1dfaed5c98b47631024302,
       0xdf7ed36acb29851044442,
       0x1dfaed59cb847631024482,
       0x1dfaed59c8b47631024502,
       0x13f9e85dcba47631025042,
       0x13f98e5dcba47631026042,
       0xa8fed5cba947631028052,
       0x1cfedba98765432108054,
       0xcfedba98765432108058,
       0xa8fed5cba946731028062,
       0x1cfedba98764532108064,
       0xcfedba98764532108068,
       0xd7fed3cba6298510480c2,
       0xd7fed3cb6a29851048142,
       0xd7fed3a6cb29851048242,
       0x1dafed5c9b847631028282,
       0x1dafed5c98b47631028302,
       0xd7fed36acb29851048442,
       0x1dafed59cb847631028482,
       0x1dafed59c8b47631028502,
       0x139fe85dcba47631029042,
       0x139f8e5dcba4763102a042,
       0x1398fe5dcba4763102c042] (by decide +kernel)
  · exact via ⟨0,6,[4,4,2,2,2,2,2,1,1,1,1,0,0,0,0,0]⟩
      [] (by decide +kernel)
  · exact via ⟨0,7,[5,3,2,2,1,1,4,2,2,2,2,0,0,0,0,0]⟩
      [] (by decide +kernel)
  · exact via ⟨0,6,[4,2,1,1,1,1,4,2,2,2,2,0,0,0,0,0]⟩
      [] (by decide +kernel)
  · exact via ⟨0,6,[4,0,0,0,0,2,0,2,0,4,2,2,2,2,2,0]⟩
      [] (by decide +kernel)
  · exact via ⟨0,4,[1,0,0,0,0,1,2,2,1,1,0,2,2,0,1,1]⟩
      [] (by decide +kernel)
  · exact via ⟨0,6,[0,0,0,1,1,1,1,1,1,0,2,0,3,2,4,4]⟩
      [] (by decide +kernel)
  · exact via ⟨0,13,[2,1,1,1,3,3,2,3,3,2,3,2,3,3,6,6]⟩
      [0xf98765edcba421301922,
       0xf98765edcba423101924,
       0xf98765edcba432101928,
       0xfedcba987654213024c2,
       0xfedcba987654231024c4,
       0xfedcba987654321024c8] (by decide +kernel)
  · exact via ⟨0,10,[2,1,1,1,1,2,2,2,2,2,2,2,2,2,5,5]⟩
      [0x2fedcba987654321018c0,
       0x2fedcba97856432101920,
       0x2fecdab987654321024c0,
       0x2fecdab97856432102520,
       0xfecdab978563214018c2,
       0xfecdab978563241018c4,
       0xfecdab978563421018c8,
       0xfecdab978564321018d0,
       0xfecdab98765321401922,
       0xfecdab98765324101924,
       0xfecdab98765342101928,
       0xfecdab98765432101930,
       0xfedcba978563214024c2,
       0xfedcba978563241024c4,
       0xfedcba978563421024c8,
       0xfedcba978564321024d0,
       0xfedcba98765321402522,
       0xfedcba98765324102524,
       0xfedcba98765342102528,
       0xfedcba98765432102530] (by decide +kernel)
  · exact via ⟨5,5,[6,0,6,6,0,6,6,6,6,12,6,6,6,6,12,18]⟩
      [] (by decide +kernel)
  · exact via ⟨5,5,[6,0,6,0,6,6,6,6,6,12,6,0,12,6,12,18]⟩
      [] (by decide +kernel)
  · exact via ⟨3,3,[4,0,2,2,2,4,4,4,4,6,4,4,4,4,6,8]⟩
      [0x1fedcba98765342104216,
       0x1fedcba9876532410421a,
       0xfedcba98765432108017,
       0xfedcba9876542310801b] (by decide +kernel)
  · exact via ⟨1,1,[6,0,0,0,0,3,0,3,0,6,0,0,0,0,0,3]⟩
      [0xfecdab965873241018c4,
       0xfecdab965873421018c8,
       0xfecdab965874321018d0,
       0xfecdab98765324101924,
       0xfecdab98765342101928,
       0xfecdab98765432101930,
       0xfedcba965873241024c4,
       0xfedcba965873421024c8,
       0xfedcba965874321024d0,
       0xfedcba98765324102524,
       0xfedcba98765342102528,
       0xfedcba98765432102530] (by decide +kernel)
  · exact via ⟨2,2,[3,0,0,0,0,3,3,3,3,6,3,3,3,3,3,6]⟩
      [0x8fedcba987654321018a0,
       0x3bfecdab965784321018c0,
       0x3bfecdab97865432101920,
       0x8fecdab987654321024a0,
       0x3bfedcba965784321024c0,
       0x3bfedcba97865432102520,
       0x13efdcba018765432940c1,
       0x13efdcba07618543294121,
       0x4fedcba98765432104141,
       0x90dbcaf87651432e420e,
       0x90dbcaf87654132e4216,
       0x90dbcaf87654312e421a,
       0x90dbcaf87654321e421c,
       0xfedcba9876514320800f,
       0xfedcba98765413208017,
       0xfedcba9876543120801b,
       0xfedcba9876543210801d] (by decide +kernel)
  · exact via ⟨0,5,[1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]⟩
      [0x3afedcba98765423100298,
       0x3afedcba987645321002a4,
       0x3afedcba97865423100318,
       0x3afedcba97864532100324,
       0x3afedcb9a8765423100498,
       0x3afedcb9a87645321004a4,
       0x3afedcb9a7865423100518,
       0x3afedcb9a7864532100524,
       0x4321087659dcbaef0a82,
       0x4321087569dcbaef0b02,
       0x4321078659dcbaef0c82,
       0x4321078569dcbaef0d02] (by decide +kernel)
  · exact via ⟨0,6,[4,4,2,2,2,2,2,1,1,1,1,0,0,0,0,0]⟩
      [] (by decide +kernel)
  · exact via ⟨0,6,[4,4,2,2,2,2,0,2,0,2,0,2,0,0,0,0]⟩
      [] (by decide +kernel)
  · exact via ⟨0,7,[4,5,2,2,2,2,2,1,0,1,0,3,2,0,0,0]⟩
      [] (by decide +kernel)
  · exact via ⟨1,1,[0,0,0,0,0,0,0,0,6,6,6,0,0,0,0,6]⟩
      [] (by decide +kernel)
  · exact via ⟨5,5,[6,6,0,0,6,6,6,6,12,12,6,6,6,6,6,12]⟩
      [0x9e64baf81d0c3275450c,
       0x9e64abf81d0c3275490c] (by decide +kernel)
  · exact via ⟨0,5,[1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]⟩
      [0x4fedcba9876543210006a,
       0x22fedc798510b236a400d8,
       0x22fedc79851036b2a400e4,
       0x2efedc9763105a48b200e8,
       0x28fedc8b95a4761302014a,
       0x28fedc8b95a41376020162,
       0x22fedc751980b236a40258,
       0x22fedc75198036b2a40264,
       0x2efedc9317605a48b20268,
       0x3fedcba98765432100294,
       0x41fedcba98765423100298,
       0x41fedcba987623541002a4,
       0x22fedc7b236a9851040306,
       0x22fedc7b236a5198040312,
       0x41fedcb54231a987600314,
       0x4343210badce65789f0318,
       0x4343210badce78659f0324,
       0x28fedc85ab94761302044a,
       0x28fedc85ab941376020462,
       0x22fedc736b2a9851040486,
       0x22fedc736b2a5198040492,
       0x41fedcb23541a987600494,
       0x4343210dcbae65789f0498,
       0x4343210dcbae78659f04a4,
       0x2efedc95a48b7631020506,
       0x2efedc95a48b3176020512,
       0x4fedcb54321a987600542,
       0x1bfedc198760b243a50858,
       0x1bfedc19876043b2a50864,
       0x64321087659dcbaef0868,
       0x1bfedc1b243a9876050b02,
       0x1bfedc143b2a9876050c82,
       0x643210dcbae87659f0d02,
       0x30fed5ac9b847631021046,
       0x29fed58cab94761302104a,
       0x30fed5ac9b843176021052,
       0x29fed58cab941376021062,
       0x30fed5a76310c9b84210c2,
       0x29fed5876130cab9421142,
       0x30fed5a31760c9b8421242,
       0x29fed5813760cab9421442,
       0x2fedcba98765432101842,
       0x30fe5dac9b847631022046,
       0x29fe5d8cab94761302204a,
       0x30fe5dac9b843176022052,
       0x29fe5d8cab941376022062,
       0x30fe5da76310c9b84220c2,
       0x29fe5d876130cab9422142,
       0x30fe5da31760c9b8422242,
       0x29fe5d813760cab9422442,
       0x2fecdba98765432102842,
       0x32bae7654f1d0c983042,
       0x30f5edac9b847631024046,
       0x29f5ed8cab94761302404a,
       0x30f5edac9b843176024052,
       0x29f5ed8cab941376024062,
       0x30f5eda76310c9b84240c2,
       0x29f5ed876130cab9424142,
       0x30f5eda31760c9b8424242,
       0x29f5ed813760cab9424442,
       0x2fcedba98765432104842,
       0x3b2ae7654f1d0c985042,
       0x3ba2e7654f1d0c986042,
       0x305fedac9b847631028046,
       0x295fed8cab94761302804a,
       0x305fedac9b843176028052,
       0x295fed8cab941376028062,
       0x305feda76310c9b84280c2,
       0x295fed876130cab9428142,
       0x305feda31760c9b8428242,
       0x295fed813760cab9428442,
       0x2cfedba98765432108842,
       0xb32ae7654f1d0c989042,
       0xb3a2e7654f1d0c98a042,
       0xba32e7654f1d0c98c042] (by decide +kernel)
  · exact via ⟨0,6,[2,2,2,2,4,2,4,0,0,0,0,2,2,0,0,0]⟩
      [] (by decide +kernel)
  · exact via ⟨0,5,[1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]⟩
      [0x47321be7654fad9c080298,
       0x47321eb7654fdac90802a4,
       0x47321be7645fad9c080318,
       0x47321eb7645fdac9080324,
       0x47321be6754fad9c080498,
       0x47321eb6754fdac90804a4,
       0x47321be6745fad9c080518,
       0x47321eb6745fdac9080524] (by decide +kernel)
  · exact via ⟨0,5,[1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]⟩
      [0x32fea9cd5b487631020286,
       0x32fea9cd5b483176020292,
       0x32fea9cd54b87631020306,
       0x32fea9cd54b83176020312,
       0x32fea9c5db487631020486,
       0x32fea9c5db483176020492,
       0x32fea9c5d4b87631020506,
       0x32fea9c5d4b83176020512,
       0x332bae7654f1d0c980a82,
       0x332bae7645f1d0c980b02,
       0x332bae6754f1d0c980c82,
       0x332bae6745f1d0c980d02] (by decide +kernel)
  · exact via ⟨0,5,[1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]⟩
      [0x16fedcba9876543210006a,
       0x1afedc5a98703421b6006c,
       0x1afedc5a98702134b60078,
       0x2efedca76310b8594200ca,
       0x29fedc798510b236a400d8,
       0x2efedca7631059b84200e2,
       0x29fedc79851036b2a400e4,
       0x31fedca763105948b200e8,
       0x2efedca76130b85942014a,
       0x29fedc798150b236a40158,
       0x2efedca7613059b8420162,
       0x29fedc79815036b2a40164,
       0x31fedca761305948b20168,
       0x2efedca31760b85942024a,
       0x29fedc751980b236a40258,
       0x2efedca3176059b8420262,
       0x29fedc75198036b2a40264,
       0x31fedca317605948b20268,
       0x15fedcba98765432100286,
       0x15fedcba98763254100292,
       0x43fedcba98765432100294,
       0x4afedcba98765423100298,
       0x4afedcba987623541002a4,
       0x14fedcba987654321002c2,
       0x15fedcba97865432100306,
       0x15fedcba97863254100312,
       0x43fedcba97865432100314,
       0x4afedcba97865423100318,
       0x4afedcba97862354100324,
       0x14fedcba97865432100342,
       0x2efedca13760b85942044a,
       0x29fedc715980b236a40458,
       0x2efedca1376059b8420462,
       0x29fedc71598036b2a40464,
       0x31fedca137605948b20468,
       0x15fedcb9a8765432100486,
       0x15fedcb9a8763254100492,
       0x43fedcb9a8765432100494,
       0x4afedcb9a8765423100498,
       0x4afedcb9a87623541004a4,
       0x14fedcb9a87654321004c2,
       0x15fedcb9a7865432100506,
       0x15fedcb9a7863254100512,
       0x43fedcb9a7865432100514,
       0x4afedcb9a7865423100518,
       0x4afedcb9a7862354100524,
       0x14fedcb9a7865432100542,
       0x1afedcba9876542310084a,
       0x20fedc298760b143a50858,
       0x1afedcba98762354100862,
       0x20fedc29876043b1a50864,
       0x9fedcba98765432100868,
       0x27fedc298510b7a63408c2,
       0x27fedc298150b7a6340942,
       0x27fedc251980b7a6340a42,
       0x3fedcba98765432100a82,
       0x3fedcba97865432100b02,
       0x27fedc215980b7a6340c42,
       0x3fedcb9a8765432100c82,
       0x3fedcb9a7865432100d02,
       0x19fedbca98765432101046,
       0x18fedbca9876542310104a,
       0x19fedbca98763254101052,
       0x21fed4398760c2b1a51054,
       0x2fedcba98765432101058,
       0x18fedbca98762354101062,
       0x2fedcba98763254101064,
       0x1fedcba98765432101068,
       0x35fed5a76310c9b84210c2,
       0x35fed5a76130c9b8421142,
       0x35fed5a31760c9b8421242,
       0x35fed5a13760c9b8421442,
       0x2fed51a9870c3b2461842,
       0x19febdca98765432102046,
       0x18febdca9876542310204a,
       0x19febdca98763254102052,
       0x21fe4d398760c2b1a52054,
       0x2fecdba98765432102058,
       0x18febdca98762354102062,
       0x2fecdba98763254102064,
       0x1fecdba98765432102068,
       0x35fe5da76310c9b84220c2,
       0x35fe5da76130c9b8422142,
       0x35fe5da31760c9b8422242,
       0x35fe5da13760c9b8422442,
       0x2fe5d1a9870c3b2462842,
       0xfedcba98765432103042,
       0x19fbedca98765432104046,
       0x18fbedca9876542310404a,
       0x19fbedca98763254104052,
       0x21f4ed398760c2b1a54054,
       0x2fcedba98765432104058,
       0x18fbedca98762354104062,
       0x2fcedba98763254104064,
       0x1fcedba98765432104068,
       0x35f5eda76310c9b84240c2,
       0x35f5eda76130c9b8424142,
       0x35f5eda31760c9b8424242,
       0x35f5eda13760c9b8424442,
       0x2f5ed1a9870c3b2464842,
       0xfdecba98765432105042,
       0xfdceba98765432106042,
       0x19bfedca98765432108046,
       0x18bfedca9876542310804a,
       0x19bfedca98763254108052,
       0x214fed398760c2b1a58054,
       0x2cfedba98765432108058,
       0x18bfedca98762354108062,
       0x2cfedba98763254108064,
       0x1cfedba98765432108068,
       0x355feda76310c9b84280c2,
       0x355feda76130c9b8428142,
       0x355feda31760c9b8428242,
       0x355feda13760c9b8428442,
       0x25fed1a9870c3b2468842,
       0xdfecba98765432109042,
       0xdfceba9876543210a042,
       0xdcfeba9876543210c042] (by decide +kernel)
  · exact via ⟨0,6,[4,4,2,2,2,2,2,1,1,1,1,0,0,0,0,0]⟩
      [] (by decide +kernel)

theorem merge1760
    (h0352 : Frontier rows0352)
    (h0416 : Frontier rows0416)
    (h1024 : Frontier rows1024)
    (h1088 : Frontier rows1088)
    (h1120 : Frontier rows1120)
    (h1152 : Frontier rows1152)
    (h1184 : Frontier rows1184)
    (h1440 : Frontier rows1440)
    (h1472 : Frontier rows1472)
    (h1504 : Frontier rows1504)
    (h1696 : Frontier rows1696)
    (h1728 : Frontier rows1728) : Frontier rows1760 := by
  refine extend ?_ links1760
  unfold ext1760
  refine put (fetch h0352 20 rfl) ?_
  refine put (fetch h0416 11 rfl) ?_
  refine put (fetch h0416 24 rfl) ?_
  refine put (fetch h0416 27 rfl) ?_
  refine put (fetch h1024 2 rfl) ?_
  refine put (fetch h1088 10 rfl) ?_
  refine put (fetch h1088 29 rfl) ?_
  refine put (fetch h1120 0 rfl) ?_
  refine put (fetch h1152 18 rfl) ?_
  refine put (fetch h1152 20 rfl) ?_
  refine put (fetch h1184 0 rfl) ?_
  refine put (fetch h1184 3 rfl) ?_
  refine put (fetch h1184 16 rfl) ?_
  refine put (fetch h1184 30 rfl) ?_
  refine put (fetch h1440 25 rfl) ?_
  refine put (fetch h1472 17 rfl) ?_
  refine put (fetch h1472 24 rfl) ?_
  refine put (fetch h1472 27 rfl) ?_
  refine put (fetch h1472 29 rfl) ?_
  refine put (fetch h1504 0 rfl) ?_
  refine put (fetch h1504 9 rfl) ?_
  refine put (fetch h1504 16 rfl) ?_
  refine put (fetch h1504 19 rfl) ?_
  refine put (fetch h1504 20 rfl) ?_
  refine put (fetch h1696 18 rfl) ?_
  refine put (fetch h1696 19 rfl) ?_
  refine put (fetch h1696 20 rfl) ?_
  refine put (fetch h1696 21 rfl) ?_
  refine put (fetch h1696 22 rfl) ?_
  refine put (fetch h1696 23 rfl) ?_
  refine put (fetch h1696 24 rfl) ?_
  refine put (fetch h1696 25 rfl) ?_
  refine put (fetch h1696 26 rfl) ?_
  refine put (fetch h1696 27 rfl) ?_
  refine put (fetch h1696 28 rfl) ?_
  refine put (fetch h1696 29 rfl) ?_
  refine put (fetch h1696 30 rfl) ?_
  refine put (fetch h1696 31 rfl) ?_
  refine put (fetch h1728 14 rfl) ?_
  refine put (fetch h1728 15 rfl) ?_
  refine put (fetch h1728 19 rfl) ?_
  refine put (fetch h1728 23 rfl) ?_
  refine put (fetch h1728 24 rfl) ?_
  refine put (fetch h1728 30 rfl) ?_
  refine put (fetch h1728 31 rfl) ?_
  exact noItems

end Eight.Table
