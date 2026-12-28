module

public import Lemma040.EightTable

@[expose] public section

namespace Eight.Table
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 12000000

def ext1664 : List Pos := [⟨13,[15,23,225,354,900,408]⟩,
  ⟨13,[15,23,225,354,900,568]⟩,
  ⟨13,[15,51,195,340,424,600]⟩,
  ⟨13,[15,51,197,338,424,664]⟩,
  ⟨13,[15,51,197,338,664,804,1128]⟩,
  ⟨3,[15,51,197,338,664,804]⟩,
  ⟨13,[15,51,197,344,804,664]⟩,
  ⟨13,[15,51,197,344,804,680]⟩,
  ⟨13,[15,51,197,344,804,706]⟩,
  ⟨13,[15,51,197,344,804,898]⟩,
  ⟨13,[15,51,197,344,804,1128]⟩,
  ⟨13,[15,51,197,344,804,1410,664]⟩,
  ⟨13,[15,51,197,344,804,1410,680]⟩,
  ⟨13,[15,51,197,344,804,1410,2216]⟩,
  ⟨3,[15,51,197,344,804,1410]⟩,
  ⟨13,[15,51,197,344,804,1602,680]⟩,
  ⟨13,[15,51,197,344,804,1602,1192]⟩,
  ⟨3,[15,51,197,344,804,1602]⟩,
  ⟨13,[15,51,197,344,1556,706]⟩,
  ⟨3,[15,51,449,596,616,898]⟩,
  ⟨13,[15,51,449,596,680,282]⟩,
  ⟨13,[15,51,449,596,680,360]⟩,
  ⟨13,[15,51,449,596,680,450]⟩,
  ⟨13,[15,51,449,596,680,1112]⟩,
  ⟨13,[15,51,449,596,680,1128,1666]⟩,
  ⟨3,[33216,36352,61440,4673,9281,18561,18176]⟩,
  ⟨3,[15,51,449,596,680,1128]⟩,
  ⟨3,[15,51,449,596,680,1218]⟩,
  ⟨13,[15,51,449,596,680,1304,294]⟩]

theorem links1664 : Linked ext1664 rows1664 := by
  unfold rows1664
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, True.intro⟩
  · exact via ⟨0,5,[3,3,1,1,2,2,2,2,2,0,0,0,0,0,0,0]⟩
      [] (by decide +kernel)
  · exact via ⟨0,4,[2,2,1,1,1,1,2,2,2,0,0,0,0,0,0,0]⟩
      [] (by decide +kernel)
  · exact via ⟨0,6,[2,2,4,2,2,2,2,0,2,4,0,0,0,0,0,0]⟩
      [] (by decide +kernel)
  · exact via ⟨0,6,[2,2,4,2,2,2,4,0,0,2,2,0,0,0,0,0]⟩
      [] (by decide +kernel)
  · exact via ⟨0,4,[1,1,2,1,2,1,2,0,1,2,1,0,0,0,0,0]⟩
      [] (by decide +kernel)
  · exact via ⟨0,6,[4,4,2,2,2,2,2,0,0,2,2,0,0,0,0,0]⟩
      [] (by decide +kernel)
  · exact via ⟨4,4,[6,12,0,0,0,0,6,6,6,9,9,3,9,9,3,6]⟩
      [] (by decide +kernel)
  · exact via ⟨5,5,[12,12,0,0,0,0,12,12,0,12,6,6,12,12,6,6]⟩
      [] (by decide +kernel)
  · exact via ⟨0,5,[1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]⟩
      [0x24fedcba98765432100126,
       0x7fedcba98765432100162,
       0x14fedcba61403782950164,
       0x7fedcba98672345100186,
       0x14fedcba610428739501a4,
       0x6fedcba987654321001c2,
       0xcfedcba45987631020306,
       0xcfedcba45891367020322,
       0x5fedcba98765432100324,
       0x13fedcba21509786340342,
       0x13fedcba21056879340382,
       0x18fedcb78a962354010462,
       0x4fedcba98765432100464,
       0x18fedcb78a694532010486,
       0x4fedcba986723451004a4,
       0x2154321d7c06bfe8a904c2,
       0x3fedcba98765432100524,
       0x2fedcba98765432100642,
       0x2fedcba98672345100682,
       0x4fedcb13087a549260702,
       0x15432eb1f78da9c060924,
       0x54328e7fab1dc0690b02,
       0x1543e2b1f78da9c061124,
       0x54382e7fab1dc0691302,
       0x154e32b1f78da9c062124,
       0x54832e7fab1dc0692302,
       0x15e432b1f78da9c064124,
       0x58432e7fab1dc0694302,
       0x1e5432b1f78da9c068124,
       0x85432e7fab1dc0698302] (by decide +kernel)
  · exact via ⟨0,6,[4,4,2,2,2,2,2,0,0,2,2,0,0,0,0,0]⟩
      [] (by decide +kernel)
  · exact via ⟨0,5,[1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]⟩
      [0x9fedcba3492705186011c,
       0x9fedcba3429071586012c,
       0x9fedcba34925170860134,
       0x9fedcba34291507860138,
       0x19fedcba61408237950158,
       0x19fedcba61403782950164,
       0x22fedcb867a95432010168,
       0x22fedcb8679a4523010194,
       0x19fedcba61047328950198,
       0x19fedcba610428739501a4,
       0x4fedcb53780a142960458,
       0x4fedcb5378042a1960464,
       0x2354321be78fad9c060468,
       0x2354321be7f8dac9060494,
       0x4fedcb53708241a960498,
       0x4fedcb537081a249604a4,
       0x6fedcb13087a549260518,
       0x6fedcb1308749a5260524,
       0x25432e87fab1dc0690918,
       0x25432e87fbad10c690924,
       0x2543e287fab1dc0691118,
       0x2543e287fbad10c691124,
       0x254e3287fab1dc0692118,
       0x254e3287fbad10c692124,
       0x25e43287fab1dc0694118,
       0x25e43287fbad10c694124,
       0x2e543287fab1dc0698118,
       0x2e543287fbad10c698124] (by decide +kernel)
  · exact via ⟨0,5,[1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]⟩
      [0x1ffedcba9876543210011a,
       0x13fedcba5384912076011c,
       0x1ffedcba98674523100126,
       0x13fedcba5348190276012c,
       0x13fedcba53842091760134,
       0x13fedcba53480219760138,
       0x13fedcba8796542301014a,
       0x12fedcba61408237950158,
       0x13fedcba87962354010162,
       0x12fedcba61403782950164,
       0x20fedcba98765432100168,
       0x13fedcba87694532010186,
       0x13fedcba87693245010192,
       0x20fedcba98674523100194,
       0x12fedcba61047328950198,
       0x12fedcba610428739501a4,
       0x21fedcba987654321001c2,
       0x10fedcba45987631020306,
       0x10fedcba4589671302030a,
       0x10fedcba45983176020312,
       0xcfedcba24938170650314,
       0x14fedcba03647125980318,
       0x10fedcba45891367020322,
       0x14fedcba03461752980324,
       0xcfedcba24391807650328,
       0x11fedcba21509786340342,
       0x11fedcba21057968340382,
       0x1cfedcb78a96542301044a,
       0x22fedcba98765432100458,
       0x1cfedcb78a962354010462,
       0x22fedcba98763254100464,
       0x25fedcba98765432100468,
       0x1cfedcb78a694532010486,
       0x1cfedcb78a693245010492,
       0x25fedcba98674523100494,
       0x22fedcba98672345100498,
       0x22fedcba986745231004a4,
       0x26fedcba987654321004c2,
       0x2fedcba98765432100518,
       0x2fedcba98674523100524,
       0x1fedcba98765432100642,
       0x1fedcba98674523100682,
       0xfedcba98765432100702,
       0x1cfedc7b8a96542301084a,
       0x22fedcab98765432100858,
       0x1cfedc7b8a962354010862,
       0x22fedcab98763254100864,
       0x25fedcab98765432100868,
       0x1cfedc7b8a694532010886,
       0x1cfedc7b8a693245010892,
       0x25fedcab98674523100894,
       0x22fedcab98672345100898,
       0x22fedcab986745231008a4,
       0x26fedcab987654321008c2,
       0x2fedcab98765432100918,
       0x2fedcab98674523100924,
       0x1fedcab98765432100a42,
       0x1fedcab98674523100a82,
       0xfedcab98765432100b02,
       0x1cfed7cb8a96542301104a,
       0x22fedacb98765432101058,
       0x1cfed7cb8a962354011062,
       0x22fedacb98763254101064,
       0x25fedacb98765432101068,
       0x1cfed7cb8a694532011086,
       0x1cfed7cb8a693245011092,
       0x25fedacb98674523101094,
       0x22fedacb98672345101098,
       0x22fedacb986745231010a4,
       0x26fedacb987654321010c2,
       0x2fedacb98765432101118,
       0x2fedacb98674523101124,
       0x1fedacb98765432101242,
       0x1fedacb98674523101282,
       0xfedacb98765432101302,
       0x1cfe7dcb8a96542301204a,
       0x22feadcb98765432102058,
       0x1cfe7dcb8a962354012062,
       0x22feadcb98763254102064,
       0x25feadcb98765432102068,
       0x1cfe7dcb8a694532012086,
       0x1cfe7dcb8a693245012092,
       0x25feadcb98674523102094,
       0x22feadcb98672345102098,
       0x22feadcb986745231020a4,
       0x26feadcb987654321020c2,
       0x2feadcb98765432102118,
       0x2feadcb98674523102124,
       0x1feadcb98765432102242,
       0x1feadcb98674523102282,
       0xfeadcb98765432102302,
       0x1cf7edcb8a96542301404a,
       0x22faedcb98765432104058,
       0x1cf7edcb8a962354014062,
       0x22faedcb98763254104064,
       0x25faedcb98765432104068,
       0x1cf7edcb8a694532014086,
       0x1cf7edcb8a693245014092,
       0x25faedcb98674523104094,
       0x22faedcb98672345104098,
       0x22faedcb986745231040a4,
       0x26faedcb987654321040c2,
       0x2faedcb98765432104118,
       0x2faedcb98674523104124,
       0x1faedcb98765432104242,
       0x1faedcb98674523104282,
       0xfaedcb98765432104302,
       0x1c7fedcb8a96542301804a,
       0x22afedcb98765432108058,
       0x1c7fedcb8a962354018062,
       0x22afedcb98763254108064,
       0x25afedcb98765432108068,
       0x1c7fedcb8a694532018086,
       0x1c7fedcb8a693245018092,
       0x25afedcb98674523108094,
       0x22afedcb98672345108098,
       0x22afedcb986745231080a4,
       0x26afedcb987654321080c2,
       0x2afedcb98765432108118,
       0x2afedcb98674523108124,
       0x1afedcb98765432108242,
       0x1afedcb98674523108282,
       0xafedcb98765432108302] (by decide +kernel)
  · exact via ⟨0,6,[4,4,2,2,2,2,2,2,2,0,0,0,0,0,0,0]⟩
      [] (by decide +kernel)
  · exact via ⟨0,6,[2,2,2,0,2,0,2,4,4,2,2,0,0,0,0,0]⟩
      [] (by decide +kernel)
  · exact via ⟨0,5,[1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]⟩
      [0x1fedcba9876543210009c,
       0x23fedcba410279865300ac,
       0x1fedcba987632541000b4,
       0x23fedcba410286795300b8,
       0x11fedcba620194587300d8,
       0x11fedcba620158947300e4,
       0x14fedcba510279684300e8,
       0x1fedcba9786543210011c,
       0x23fedcba4012798653012c,
       0x1fedcba97863254100134,
       0x23fedcba40128679530138,
       0x11fedcba60219458730158,
       0x11fedcba60215894730164,
       0x14fedcba50127968430168,
       0x10fedcba71059328640198,
       0x10fedcba710528936401a4,
       0xefedcba16509243870258,
       0xefedcba16504392870264,
       0x21fedcba98765432100268,
       0x11fedcba12069458370298,
       0x11fedcba120658943702a4,
       0x14fedcba210579683402a8,
       0x11fedcba10269458370318,
       0x11fedcba10265894370324,
       0x14fedcba20157968340328,
       0xfedcba98765432100494,
       0x28fedcb84102a679530498,
       0x28fedcb8410279a65304a4,
       0xfedcba97865432100514,
       0x28fedcb84012a679530518,
       0x28fedcb8401279a6530524,
       0xfedcab98765432100894,
       0x28fedc8b4102a679530898,
       0x28fedc8b410279a65308a4,
       0xfedcab97865432100914,
       0x28fedc8b4012a679530918,
       0x28fedc8b401279a6530924,
       0xfedacb98765432101094,
       0x28fed8cb4102a679531098,
       0x28fed8cb410279a65310a4,
       0xfedacb97865432101114,
       0x28fed8cb4012a679531118,
       0x28fed8cb401279a6531124,
       0xfeadcb98765432102094,
       0x28fe8dcb4102a679532098,
       0x28fe8dcb410279a65320a4,
       0xfeadcb97865432102114,
       0x28fe8dcb4012a679532118,
       0x28fe8dcb401279a6532124,
       0xfaedcb98765432104094,
       0x28f8edcb4102a679534098,
       0x28f8edcb410279a65340a4,
       0xfaedcb97865432104114,
       0x28f8edcb4012a679534118,
       0x28f8edcb401279a6534124,
       0xafedcb98765432108094,
       0x288fedcb4102a679538098,
       0x288fedcb410279a65380a4,
       0xafedcb97865432108114,
       0x288fedcb4012a679538118,
       0x288fedcb401279a6538124] (by decide +kernel)
  · exact via ⟨0,6,[2,2,2,2,4,2,4,0,0,2,2,0,0,0,0,0]⟩
      [] (by decide +kernel)
  · exact via ⟨0,6,[4,4,2,2,2,2,2,2,2,0,0,0,0,0,0,0]⟩
      [] (by decide +kernel)
  · exact via ⟨0,6,[4,4,2,2,2,2,2,2,2,0,0,0,0,0,0,0]⟩
      [] (by decide +kernel)
  · exact via ⟨0,4,[1,1,1,2,2,1,1,2,0,2,1,0,0,0,0,0]⟩
      [] (by decide +kernel)
  · exact via ⟨0,6,[4,4,2,2,2,2,2,2,2,0,0,0,0,0,0,0]⟩
      [] (by decide +kernel)
  · exact via ⟨0,6,[4,4,2,2,2,2,2,2,2,0,0,0,0,0,0,0]⟩
      [] (by decide +kernel)
  · exact via ⟨0,4,[1,1,2,1,2,1,2,1,0,2,0,1,0,0,0,0]⟩
      [] (by decide +kernel)
  · exact via ⟨1,1,[2,1,1,0,0,0,2,2,1,2,2,1,2,2,1,2]⟩
      [] (by decide +kernel)
  · exact via ⟨0,5,[1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]⟩
      [0x3fedcba987654321000a6,
       0x2fedcba987654321001a4,
       0x24fedcb96a7823540102a2,
       0x2fedca91b3425608702a4,
       0x24fedcb69a784532010486,
       0x2fedca19b3406528704a4,
       0xf5432eab8f71dc0960682,
       0x1fedcba987654321008a4,
       0x1054321eb78fdac9060924,
       0x54312eb87fdac90610a4,
       0x54132eb87fdac90620a4,
       0x51432eb87fdac90640a4,
       0x15432eb87fdac90680a4] (by decide +kernel)
  · exact via ⟨0,5,[1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]⟩
      [0x7fedcba9876543210009a,
       0x2afedcba5834912076009c,
       0x7fedcb9a87645231000a6,
       0x2afedcb5a83419027600ac,
       0x2afedcba583420917600b4,
       0x2afedcb5a83402197600b8,
       0x7fedcba9786543210011a,
       0x2afedcba5384912076011c,
       0x7fedcb9a7864523100126,
       0x2afedcb5a384190276012c,
       0x2afedcba53842091760134,
       0x2afedcb5a3840219760138,
       0x6fedcba98765432100198,
       0x6fedcba987632541001a4,
       0x26fedcb96a78542301028a,
       0x5fedcba98765432100298,
       0x26fedcb96a7823540102a2,
       0x5fedcba987632541002a4,
       0x32fedcba987654321002a8,
       0x26fedcb967a8542301030a,
       0x5fedcba97865432100318,
       0x26fedcb967a82354010322,
       0x5fedcba97863254100324,
       0x32fedcba97865432100328,
       0x26fedcb69a784532010486,
       0x26fedcb69a783245010492,
       0x32fedcb9a8764523100494,
       0x5fedcb9a8762345100498,
       0x5fedcb9a87645231004a4,
       0x26fedcb697a84532010506,
       0x26fedcb697a83245010512,
       0x32fedcb9a7864523100514,
       0x5fedcb9a7862345100518,
       0x5fedcb9a7864523100524,
       0xdfedcb76a895432010682,
       0xdfedcb768a95432010702,
       0xfedcba98765432100898,
       0xfedcb9a87645231008a4,
       0xfedcba97865432100918,
       0xfedcb9a7864523100924,
       0xfedbca98765432101098,
       0xfedbc9a87645231010a4,
       0xfedbca97865432101118,
       0xfedbc9a7864523101124,
       0xfebdca98765432102098,
       0xfebdc9a87645231020a4,
       0xfebdca97865432102118,
       0xfebdc9a7864523102124,
       0xfbedca98765432104098,
       0xfbedc9a87645231040a4,
       0xfbedca97865432104118,
       0xfbedc9a7864523104124,
       0xbfedca98765432108098,
       0xbfedc9a87645231080a4,
       0xbfedca97865432108118,
       0xbfedc9a7864523108124] (by decide +kernel)
  · exact via ⟨0,5,[3,3,2,2,1,1,2,2,2,0,0,0,0,0,0,0]⟩
      [] (by decide +kernel)
  · exact via ⟨0,4,[2,2,1,1,1,1,2,2,2,0,0,0,0,0,0,0]⟩
      [] (by decide +kernel)
  · exact via ⟨0,6,[4,4,2,2,2,2,2,0,0,2,2,0,0,0,0,0]⟩
      [] (by decide +kernel)
  · exact via ⟨0,5,[1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]⟩
      [] (by decide +kernel)
  · exact via ⟨0,5,[1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]⟩
      [] (by decide +kernel)
  · exact via ⟨0,5,[1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]⟩
      [0x4fedcba987654321000ca,
       0x4fedcba987632541000e2,
       0x10fedcb53a4291608700e8,
       0x3fedcba987654321001c2,
       0x28fedcba4958761302028a,
       0x28fedcba495813760202a2,
       0x38fedcba986745231002a8,
       0x4fedcb83501a7962402c2,
       0x10fedcba98765432100382,
       0x28fedcb4a985761302044a,
       0x28fedcb4a9851376020462,
       0x38fedcb9a8764523100468,
       0x4fedcb38510a7962404c2,
       0x10fedcb9a8675432100542,
       0x2fedcba98765432100642,
       0x2fedcb9a8675432100682,
       0x39fedcb53942a180760702,
       0x1fedcba987654321008c2,
       0xfedcba98765432100a82,
       0xfedcb9a8675432100c42,
       0x1fedbca987654321010c2,
       0xfedbca98765432101282,
       0xfedbc9a8675432101442,
       0x1febdca987654321020c2,
       0xfebdca98765432102282,
       0xfebdc9a8675432102442,
       0x1fbedca987654321040c2,
       0xfbedca98765432104282,
       0xfbedc9a8675432104442,
       0x1bfedca987654321080c2,
       0xbfedca98765432108282,
       0xbfedc9a8675432108442] (by decide +kernel)
  · exact via ⟨0,6,[4,4,2,2,2,2,2,2,2,0,0,0,0,0,0,0]⟩
      [] (by decide +kernel)

theorem merge1664
    (h0000 : Frontier rows0000)
    (h0864 : Frontier rows0864)
    (h0928 : Frontier rows0928)
    (h0960 : Frontier rows0960)
    (h1632 : Frontier rows1632) : Frontier rows1664 := by
  refine extend ?_ links1664
  unfold ext1664
  refine put (fetch h0000 16 rfl) ?_
  refine put (fetch h0000 17 rfl) ?_
  refine put (fetch h0864 26 rfl) ?_
  refine put (fetch h0928 6 rfl) ?_
  refine put (fetch h0928 17 rfl) ?_
  refine put (fetch h0928 18 rfl) ?_
  refine put (fetch h0960 4 rfl) ?_
  refine put (fetch h0960 5 rfl) ?_
  refine put (fetch h0960 6 rfl) ?_
  refine put (fetch h0960 7 rfl) ?_
  refine put (fetch h0960 8 rfl) ?_
  refine put (fetch h0960 12 rfl) ?_
  refine put (fetch h0960 13 rfl) ?_
  refine put (fetch h0960 14 rfl) ?_
  refine put (fetch h0960 15 rfl) ?_
  refine put (fetch h0960 16 rfl) ?_
  refine put (fetch h0960 17 rfl) ?_
  refine put (fetch h0960 18 rfl) ?_
  refine put (fetch h0960 20 rfl) ?_
  refine put (fetch h1632 14 rfl) ?_
  refine put (fetch h1632 22 rfl) ?_
  refine put (fetch h1632 23 rfl) ?_
  refine put (fetch h1632 24 rfl) ?_
  refine put (fetch h1632 25 rfl) ?_
  refine put (fetch h1632 26 rfl) ?_
  refine put (fetch h1632 28 rfl) ?_
  refine put (fetch h1632 29 rfl) ?_
  refine put (fetch h1632 30 rfl) ?_
  refine put (fetch h1632 31 rfl) ?_
  exact noItems

end Eight.Table
