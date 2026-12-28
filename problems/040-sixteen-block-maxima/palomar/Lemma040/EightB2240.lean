module

public import Lemma040.EightTable

@[expose] public section

namespace Eight.Table
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 12000000

def ext2240 : List Pos := [⟨13,[15,51,197,344,804,1602,1192]⟩,
  ⟨13,[15,51,449,596,1176,1794,300]⟩,
  ⟨3,[33216,36352,61440,4673,9282,17026,6402,10369]⟩,
  ⟨3,[33216,36352,61440,4673,9282,17026,6402,32783]⟩,
  ⟨3,[33216,36352,61440,4673,9282,17026,6402,18544,36906]⟩,
  ⟨3,[33216,36352,61440,4673,9282,17026,6402,18544,33330]⟩,
  ⟨3,[33216,36352,61440,4673,9282,17026,6402,18544,18508,49159]⟩]

theorem links2240 : Linked ext2240 rows2240 := by
  unfold rows2240
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, True.intro⟩
  · exact via ⟨2,2,[0,0,0,0,0,0,6,6,6,3,3,3,3,3,3,6]⟩
      [0x3fedcba98765342108017,
       0x3fedcba98763542108027,
       0x4fba9edc7864523108216,
       0x4fba9edc7865423108226,
       0x6fba9edc7865432108807,
       0x4fedcba98764523109016,
       0x4fedcba9876453210901a,
       0x4fedcba98765423109026,
       0x4fedcba9876543210902a,
       0x6fedcba9876543210c007] (by decide +kernel)
  · exact via ⟨3,3,[0,4,0,0,0,0,10,6,8,2,6,4,6,8,4,4]⟩
      [0x4fedcba98765342108017,
       0x4fedcba9876352410802b,
       0x5fba9edc7864523108216,
       0x5fba9edc786543210822a,
       0x5fedcba98764523109016,
       0x5fedcba9876453210901a,
       0x5fedcba98765423109026,
       0x5fedcba9876543210902a] (by decide +kernel)
  · exact via ⟨2,2,[0,0,0,0,0,0,6,6,6,3,3,3,3,3,3,6]⟩
      [0x5fedcba98765342108017,
       0x5fedcba98763542108027,
       0x6fba9edc7864523108216,
       0x6fba9edc7865423108226,
       0x6fba9edc786543210822a,
       0x8fba9edc7865432108807,
       0x6fedcba98764523109016,
       0x6fedcba9876453210901a,
       0x6fedcba98765423109026,
       0x8fedcba9876543210c007] (by decide +kernel)
  · exact via ⟨5,5,[0,0,0,0,0,6,18,12,12,6,6,12,6,6,12,12]⟩
      [0x2fedcba98765432101494,
       0x1fedcba98765432101498,
       0xfedcba98765432102314,
       0x6fedcba98765342108017,
       0x6fedcba98763542108027,
       0x6fedcba9876352410802b,
       0x7fba9edc7864523108216,
       0x7fba9edc7865423108226,
       0x7fba9edc786543210822a,
       0x9fba9edc7865432108807,
       0x7fedcba98764523109016,
       0x7fedcba9876453210901a,
       0x7fedcba98765423109026,
       0x7fedcba9876543210902a,
       0x9fedcba9876543210c007] (by decide +kernel)
  · exact via ⟨1,1,[0,0,0,0,0,0,6,0,0,0,0,6,0,0,6,0]⟩
      [0xfedcba98764532101494,
       0xfedcba98764523101498,
       0xfedcba987654321014a4,
       0xfedcba987654231014a8,
       0xfba9edc7864532102314,
       0xfba9edc7864523102318,
       0xfba9edc7865432102324,
       0xfba9edc7865423102328,
       0x7fedcba98765342108017,
       0x7fedcba9876532410801b,
       0x7fedcba98763542108027,
       0x7fedcba9876352410802b,
       0x8fba9edc7864523108216,
       0x8fba9edc786453210821a,
       0x8fba9edc7865423108226,
       0x8fba9edc786543210822a,
       0x8fedcba98764523109016,
       0x8fedcba9876453210901a,
       0x8fedcba98765423109026,
       0x8fedcba9876543210902a] (by decide +kernel)
  · exact via ⟨37,37,[18,36,0,0,36,0,126,84,72,78,84,48,18,72,48,60]⟩
      [0x8fedcba98765342108017,
       0x8fedcba98763254108033,
       0x9fba9edc7864523108216,
       0x9fba9edc786453210821a,
       0x9fba9edc7865423108226,
       0xafedcba98765432108232,
       0x9fedcba98764523109016,
       0xafba9edc7865432109032] (by decide +kernel)
  · exact via ⟨2,2,[3,3,3,0,0,0,6,3,3,3,3,3,3,3,3,3]⟩
      [0xfedcba98765432102318,
       0x9fedcba98763254108033,
       0xafba9edc786453210821a,
       0xbfedcba98765432108232,
       0xbfba9edc7865432109032] (by decide +kernel)
  · exact via ⟨4,4,[6,3,3,0,3,3,9,6,6,6,6,6,6,6,6,6]⟩
      [0x1fedcba98765432102318,
       0xafedcba98765342108017,
       0xafedcba98763542108027,
       0xafedcba98763254108033,
       0xfedcba9876543210804e,
       0xbfba9edc7864523108216,
       0xbfba9edc786453210821a,
       0xbfba9edc7865423108226,
       0xcfedcba98765432108232,
       0xbfedcba98764523109016,
       0xbfedcba98765423109026,
       0xcfba9edc7865432109032] (by decide +kernel)
  · exact via ⟨17,17,[18,18,6,0,6,12,42,30,30,30,30,24,24,30,24,30]⟩
      [0xfedcba98765432101494,
       0x2fedcba98765432102318,
       0xbfedcba98765342108017,
       0xbfedcba98763542108027,
       0xbfedcba98763254108033,
       0xcfba9edc7864523108216,
       0xcfba9edc786453210821a,
       0xcfba9edc7865423108226,
       0xdfedcba98765432108232,
       0xcfedcba98764523109016,
       0xcfedcba98765423109026,
       0xdfba9edc7865432109032] (by decide +kernel)
  · exact via ⟨17,17,[21,18,9,0,3,12,42,27,30,30,27,24,27,30,24,30]⟩
      [0x1fedcba98765432101494,
       0xfedcba987654321014b0,
       0x3fedcba98765432102318,
       0x4fedcba9876543210484c,
       0xcfedcba98765342108017,
       0xcfedcba98763542108027,
       0xcfedcba98763254108033,
       0x2fedcba9876543210804e,
       0xdfba9edc7864523108216,
       0xdfba9edc786453210821a,
       0xdfba9edc7865423108226,
       0xefedcba98765432108232,
       0xdfedcba98764523109016,
       0xdfedcba98765423109026,
       0xefba9edc7865432109032] (by decide +kernel)
  · exact via ⟨14,14,[9,18,0,0,0,9,45,33,27,30,33,15,9,27,15,21]⟩
      [0x5fedcba9876543210484c,
       0xfedcba98765432104854,
       0xdfedcba9876352410802b,
       0xdfedcba98763254108033,
       0xefba9edc786453210821a,
       0xefba9edc7865423108226,
       0xefba9edc786543210822a,
       0xffedcba98765432108232,
       0xefedcba9876543210902a,
       0xffba9edc7865432109032] (by decide +kernel)
  · exact via ⟨8,8,[6,9,0,0,3,3,24,18,15,15,18,9,9,15,9,15]⟩
      [0x6fedcba9876543210484c,
       0x1fedcba98765432104854,
       0xfedcba98765432104868,
       0xefedcba98765342108017,
       0xefedcba9876352410802b,
       0xefedcba98763254108033,
       0xffba9edc7864523108216,
       0xffba9edc786453210821a,
       0xffba9edc7865423108226,
       0xffba9edc786543210822a,
       0x10fedcba98765432108232,
       0xffedcba98764523109016,
       0xffedcba9876543210902a,
       0x10fba9edc7865432109032] (by decide +kernel)
  · exact via ⟨5,5,[4,4,0,0,0,4,14,14,12,8,8,6,8,6,6,12]⟩
      [0xfedcba98765432102318,
       0x7fedcba9876543210484c,
       0xffedcba98763542108027,
       0xffedcba9876352410802b,
       0xffedcba98763254108033,
       0x10fba9edc786453210821a,
       0x10fba9edc7865423108226,
       0x10fba9edc786543210822a,
       0x11fedcba98765432108232,
       0x10fedcba98764523109016,
       0x10fedcba98765423109026,
       0x10fedcba9876543210902a,
       0x11fba9edc7865432109032] (by decide +kernel)
  · exact via ⟨23,23,[30,18,12,0,12,12,54,42,42,36,36,30,36,36,30,42]⟩
      [0xfedcba987654321014a8,
       0x1fedcba98765432102318,
       0x10fedcba98765342108017,
       0x10fedcba98763542108027,
       0x10fedcba98763254108033,
       0x11fba9edc7864523108216,
       0x11fba9edc786453210821a,
       0x11fba9edc7865423108226,
       0x12fedcba98765432108232,
       0x11fedcba98764523109016,
       0x11fedcba98765423109026,
       0x11fedcba9876543210902a,
       0x12fba9edc7865432109032] (by decide +kernel)
  · exact via ⟨17,17,[18,18,6,0,6,12,42,30,30,30,30,24,24,30,24,30]⟩
      [0xfedcba98765432101494,
       0x1fedcba987654321014a8,
       0x2fedcba98765432102318,
       0x11fedcba98765342108017,
       0x11fedcba98763542108027,
       0x11fedcba9876352410802b,
       0x11fedcba98763254108033,
       0x12fba9edc7864523108216,
       0x12fba9edc786453210821a,
       0x12fba9edc7865423108226,
       0x12fba9edc786543210822a,
       0x13fedcba98765432108232,
       0x12fedcba98764523109016,
       0x12fedcba98765423109026,
       0x12fedcba9876543210902a,
       0x13fba9edc7865432109032] (by decide +kernel)
  · exact via ⟨26,26,[33,24,18,0,12,12,66,48,51,39,39,33,39,42,33,48]⟩
      [0x2fedcba987654321014a8,
       0xfedcba987654321014b0,
       0x3fedcba98765432102318,
       0xafedcba9876543210484c,
       0x12fedcba98765342108017,
       0x12fedcba98763542108027,
       0x12fedcba98763254108033,
       0x13fba9edc7864523108216,
       0x13fba9edc786453210821a,
       0x13fba9edc7865423108226,
       0x14fedcba98765432108232,
       0x13fedcba98764523109016,
       0x13fedcba98765423109026,
       0x13fedcba9876543210902a,
       0x14fba9edc7865432109032] (by decide +kernel)
  · exact via ⟨17,17,[24,21,9,0,0,15,45,27,30,33,27,21,24,30,21,27]⟩
      [0xfedcba98765432101494,
       0x3fedcba987654321014a8,
       0x1fedcba987654321014b0,
       0x4fedcba98765432102318,
       0xbfedcba9876543210484c,
       0x6fedcba98765432104854,
       0x13fedcba98765342108017,
       0x13fedcba98763542108027,
       0x13fedcba9876352410802b,
       0x13fedcba98763254108033,
       0x14fba9edc7864523108216,
       0x14fba9edc786453210821a,
       0x14fba9edc786543210822a,
       0x15fedcba98765432108232,
       0x14fedcba98764523109016,
       0x14fedcba98765423109026,
       0x14fedcba9876543210902a,
       0x15fba9edc7865432109032] (by decide +kernel)
  · exact via ⟨19,19,[30,18,0,0,12,12,54,42,42,30,18,24,30,18,24,42]⟩
      [0xfba9edc7864532101494,
       0xfba9edc7864523101498,
       0xfba9edc78654321014a4,
       0xfba9edc78654231014a8,
       0xfedcba98764532102314,
       0xfedcba98764523102318,
       0xfedcba98765432102324,
       0xfedcba98765423102328,
       0xcfedcba9876543210484c,
       0x14fedcba98765342108017,
       0x14fedcba9876532410801b,
       0x14fedcba98763542108027,
       0x14fedcba9876352410802b,
       0x15fba9edc7864523108216,
       0x15fba9edc786453210821a,
       0x15fba9edc7865423108226,
       0x15fba9edc786543210822a,
       0x15fedcba98764523109016,
       0x15fedcba9876453210901a,
       0x15fedcba98765423109026,
       0x15fedcba9876543210902a] (by decide +kernel)
  · exact via ⟨3,3,[6,4,0,0,0,0,6,4,4,6,4,4,6,4,4,8]⟩
      [0x14fedcba98765432102881,
       0x14fceda9b6875432104501,
       0xf876decab9325410148c,
       0xf876decab93524101494,
       0xf876decab93542101498,
       0xf876decab953241014a4,
       0xf876decab953421014a8,
       0xf876decab954321014b0,
       0xfdec876ba9325410230c,
       0xfdec876ba93524102314,
       0xfdec876ba93542102318,
       0xfdec876ba95324102324,
       0xfdec876ba95342102328,
       0xfdec876ba95432102330,
       0xfedcba9876325410484c,
       0xfedcba98763524104854,
       0xfedcba98763542104858,
       0xfedcba98765324104864,
       0xfedcba98765342104868,
       0xfedcba98765432104870] (by decide +kernel)
  · exact via ⟨0,5,[1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]⟩
      [0x14fedcb8a739621054009c,
       0x13fedcb6982a37140500aa,
       0x13fedcb6a73928104500ac,
       0x13fedcb68924103a7500b8,
       0x13fedcb68923a7410500c6,
       0x13fedcb67a3298014500cc,
       0x13fedcb6982140a37500d4,
       0x14fedcb8a73105962400e2,
       0x13fedcb6a73104928500e4,
       0x13fedcb67a3014298500e8,
       0x13fedcb6a379821405011a,
       0x13fedcb6928a731045011c,
       0x14fedcb8a379261504012a,
       0x13fedcb682940137a50138,
       0x13fedcb682937a40150146,
       0x13fedcb673a2890415014a,
       0x13fedcb6a3714098250152,
       0x14fedcb8a3715092640154,
       0x13fedcb673a04128950158,
       0x13fedcb6928104a7350162,
       0x13fedcb64108923a750198,
       0x13fedcb640182937a501a8,
       0x13fedcb64103a7892501c2,
       0x13fedcb640137a829501c4,
       0x14fedcb85103a7296401c8,
       0x13fedcb63a789241050216,
       0x13fedcb62987a30145021c,
       0x13fedcb637a82940150226,
       0x13fedcb628973a0415022a,
       0x13fedcb63a741089250232,
       0x13fedcb637a40182950234,
       0x14fedcb83a751029640238,
       0x14fedcb83a729651040246,
       0x13fedcb628904173a50254,
       0x13fedcb62980147a350262,
       0x13fedcb6140982a3750294,
       0x13fedcb6140a37982502a2,
       0x14fedcb8150a37926402a4,
       0x13fedcb604173a289502a8,
       0x13fedcb604128973a502c4,
       0x14fedcb8105a7396240312,
       0x13fedcb6104a7392850314,
       0x13fedcb60147a329850318,
       0x13fedcb6104928a7350322,
       0x13fedcb60142987a350342,
       0x543201deca9b678f08a8,
       0x543201edc9ab768f08c4,
       0x543201dceab9687f0918,
       0x543201ecd9ba786f0942,
       0x543201cdeba9867f0a14,
       0x543201cedb9a876f0a22,
       0x543021deca9b678f10a8,
       0x543021edc9ab768f10c4,
       0x543021dceab9687f1118,
       0x543021ecd9ba786f1142,
       0x543021cdeba9867f1214,
       0x543021cedb9a876f1222,
       0x540321deca9b678f20a8,
       0x540321edc9ab768f20c4,
       0x540321dceab9687f2118,
       0x540321ecd9ba786f2142,
       0x540321cdeba9867f2214,
       0x540321cedb9a876f2222,
       0x504321deca9b678f40a8,
       0x504321edc9ab768f40c4,
       0x504321dceab9687f4118,
       0x504321ecd9ba786f4142,
       0x504321cdeba9867f4214,
       0x504321cedb9a876f4222,
       0x54321deca9b678f80a8,
       0x54321edc9ab768f80c4,
       0x54321dceab9687f8118,
       0x54321ecd9ba786f8142,
       0x54321cdeba9867f8214,
       0x54321cedb9a876f8222] (by decide +kernel)
  · exact via ⟨19,19,[21,18,27,18,18,0,36,30,27,45,21,27,21,21,24,30]⟩
      [] (by decide +kernel)
  · exact via ⟨11,11,[12,18,12,12,0,12,30,12,18,18,12,12,12,12,18,12]⟩
      [] (by decide +kernel)
  · exact via ⟨11,11,[12,18,12,0,0,0,24,18,18,18,24,18,12,18,12,24]⟩
      [0x1fedcba98765432104258] (by decide +kernel)
  · exact via ⟨4,4,[3,9,6,0,0,0,9,9,6,6,6,6,6,9,3,6]⟩
      [0x2fedcba98765432104258] (by decide +kernel)
  · exact via ⟨11,11,[12,18,18,0,0,0,24,24,18,18,18,12,12,24,12,18]⟩
      [0x3fedcba98765432104258] (by decide +kernel)
  · exact via ⟨6,6,[6,10,9,2,0,2,12,11,9,10,11,8,5,11,7,11]⟩
      [0x2fedcba98765432101514,
       0x1fedcba98765432101892,
       0xfedcba98765432102911,
       0x4fedcba98765432104258,
       0x3fedcba98765432104268] (by decide +kernel)
  · exact via ⟨5,5,[12,12,0,0,0,0,18,6,12,0,6,0,12,6,12,6]⟩
      [] (by decide +kernel)
  · exact via ⟨2,2,[6,3,0,0,0,0,6,3,3,3,3,3,6,0,3,3]⟩
      [] (by decide +kernel)
  · exact via ⟨43,43,[60,72,48,36,36,0,78,66,90,36,72,36,48,36,60,78]⟩
      [0xfedcba987654321018a2,
       0x1fedcba98765432102921,
       0x2fedcba98765432104864] (by decide +kernel)
  · exact via ⟨6,6,[2,15,10,0,0,0,6,21,11,15,12,5,3,3,15,9]⟩
      [0x2fedcba98765432102921] (by decide +kernel)
  · exact via ⟨55,55,[102,84,48,48,24,0,132,78,96,72,90,48,96,36,78,96]⟩
      [0x2fedcba987654321018a2,
       0x1fedcba98765432102911,
       0x3fedcba98765432102921,
       0xfedcba987654321042a2,
       0x4fedcba98765432104864] (by decide +kernel)
  · exact via ⟨5,5,[6,9,6,6,0,0,12,9,9,6,3,6,6,9,6,9]⟩
      [0xfedcba98765432101524] (by decide +kernel)

theorem merge2240
    (h0960 : Frontier rows0960)
    (h1696 : Frontier rows1696)
    (h1984 : Frontier rows1984)
    (h2176 : Frontier rows2176)
    (h2208 : Frontier rows2208) : Frontier rows2240 := by
  refine extend ?_ links2240
  unfold ext2240
  refine put (fetch h0960 17 rfl) ?_
  refine put (fetch h1696 3 rfl) ?_
  refine put (fetch h1984 12 rfl) ?_
  refine put (fetch h2176 10 rfl) ?_
  refine put (fetch h2208 29 rfl) ?_
  refine put (fetch h2208 30 rfl) ?_
  refine put (fetch h2208 31 rfl) ?_
  exact noItems

end Eight.Table
