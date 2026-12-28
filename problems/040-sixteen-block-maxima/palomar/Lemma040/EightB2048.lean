module

public import Lemma040.EightTable

@[expose] public section

namespace Eight.Table
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 12000000

def ext2048 : List Pos := [⟨3,[33216,36352,61440,4673,9282,17026,6402,32783,18516,10373]⟩,
  ⟨3,[33216,36352,61440,4673,9282,17026,6402,32783,18516,8984,5260,17681]⟩,
  ⟨3,[33216,36352,61440,4673,9282,17026,6402,32783,18516,8984,5260,17697,10377]⟩,
  ⟨3,[33216,36352,61440,4673,9282,17026,6402,32783,18516,8984,5260,17697,10401,32874]⟩,
  ⟨3,[33216,36352,61440,4673,9282,17026,6402,32783,18516,8984,5260,17697,10401,33318]⟩]

theorem links2048 : Linked ext2048 rows2048 := by
  unfold rows2048
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, True.intro⟩
  · exact via ⟨11,11,[18,12,12,12,0,0,0,0,0,12,0,6,42,42,48,12]⟩
      [0x3fedcba9876543210806a,
       0x4fedcba98765432108226] (by decide +kernel)
  · exact via ⟨1,1,[2,0,0,2,0,0,2,0,2,0,0,2,4,2,2,2]⟩
      [0xfedcba98765432102324,
       0x5fedcba98765432108226] (by decide +kernel)
  · exact via ⟨1,1,[2,0,2,0,0,0,0,0,2,2,0,2,4,2,2,2]⟩
      [0xfedcba98765432104868,
       0x5fedcba9876543210806a] (by decide +kernel)
  · exact via ⟨5,5,[10,4,4,4,4,0,4,4,4,8,4,6,14,10,12,8]⟩
      [0xfedcba98765432102324,
       0x1fedcba98765432104868,
       0x6fedcba9876543210806a,
       0x7fedcba98765432108226] (by decide +kernel)
  · exact via ⟨7,7,[6,12,6,6,0,0,12,0,12,12,12,12,18,12,12,12]⟩
      [0x4fedcba98765432102885,
       0x6fedcba98765432102889,
       0x51b8ce79da65432f02891,
       0xfedcba987654321028a1] (by decide +kernel)
  · exact via ⟨10,10,[6,18,15,0,0,0,21,6,18,18,18,6,21,24,18,21]⟩
      [0x5fedcba98765432102885,
       0x7fedcba98765432102889,
       0x61b8ce79da65432f02891,
       0x1fedcba987654321028a1,
       0xfedcba98765432104868] (by decide +kernel)
  · exact via ⟨10,10,[6,18,0,15,0,0,18,6,18,21,18,24,21,6,18,21]⟩
      [0xfedcba98765432102324,
       0x6fedcba98765432102885,
       0x8fedcba98765432102889,
       0x71b8ce79da65432f02891,
       0x2fedcba987654321028a1] (by decide +kernel)
  · exact via ⟨65,65,[66,108,48,48,48,0,114,72,108,114,108,72,114,72,108,120]⟩
      [0x1fedcba98765432102324,
       0x7fedcba98765432102885,
       0x9fedcba98765432102889,
       0x81b8ce79da65432f02891,
       0x3fedcba987654321028a1,
       0xfedcba98765432104868] (by decide +kernel)
  · exact via ⟨1,1,[1,1,1,1,1,0,1,1,1,1,1,1,2,2,2,2]⟩
      [0x1b8ce79da65432f028a1,
       0xfedcba98765432104521] (by decide +kernel)
  · exact via ⟨4,4,[0,9,6,6,3,3,3,3,6,3,3,6,9,6,6,9]⟩
      [0xfedcba98765432101491,
       0xa1b8ce79da65432f02891,
       0x11b8ce79da65432f028a1,
       0xafedcba98765432104511,
       0x1fedcba98765432104521] (by decide +kernel)
  · exact via ⟨9,9,[7,13,9,15,6,0,13,11,12,21,11,13,11,12,13,13]⟩
      [0xafedcba98765432102885,
       0xb1b8ce79da65432f02891,
       0x21b8ce79da65432f028a1,
       0xafba9edc7865432104505,
       0xbfedcba98765432104511,
       0x2fedcba98765432104521,
       0xfedcba98765432109032] (by decide +kernel)
  · exact via ⟨3,3,[2,4,4,4,2,0,4,4,4,6,4,4,4,4,4,6]⟩
      [0x2fedcba98765432101491,
       0xc1b8ce79da65432f02891,
       0x31b8ce79da65432f028a1,
       0xcfedcba98765432104511,
       0x3fedcba98765432104521,
       0xfedcba98765432104868,
       0x1fedcba98765432109032] (by decide +kernel)
  · exact via ⟨25,25,[42,36,48,0,24,24,30,24,36,66,24,24,30,36,24,36]⟩
      [] (by decide +kernel)
  · exact via ⟨1,1,[6,0,0,0,6,0,0,0,0,6,0,0,0,0,0,0]⟩
      [] (by decide +kernel)
  · exact via ⟨12,12,[24,17,7,7,22,0,16,16,9,33,11,16,16,16,11,17]⟩
      [0x1fedcba98765432102324,
       0xfedcba98765432104521] (by decide +kernel)
  · exact via ⟨1,1,[0,6,0,0,6,0,0,0,0,6,0,0,0,0,0,6]⟩
      [0xfedcba987654321028a1,
       0x1b8ce79da65432f04521] (by decide +kernel)
  · exact via ⟨8,8,[15,9,9,0,12,0,12,3,12,12,12,15,12,15,12,15]⟩
      [0x4fedcba9876543210148c] (by decide +kernel)
  · exact via ⟨5,5,[12,6,6,6,6,0,6,6,6,6,6,6,6,6,6,6]⟩
      [0xfedcba98765432102324,
       0x1fedcba98765432108232] (by decide +kernel)
  · exact via ⟨4,4,[7,5,3,2,6,0,6,5,5,5,5,6,6,6,7,7]⟩
      [0x6fedcba9876543210148c,
       0xfedcba9876543210230c,
       0x1fedcba98765432102324,
       0x2fedcba98765432108232] (by decide +kernel)
  · exact via ⟨7,7,[18,6,6,6,12,0,15,0,6,6,9,0,15,24,9,6]⟩
      [] (by decide +kernel)
  · exact via ⟨2,2,[4,2,2,2,2,0,3,2,2,4,3,2,3,4,3,2]⟩
      [0xfedcba98765432108033] (by decide +kernel)
  · exact via ⟨31,31,[60,42,36,36,42,0,36,36,18,78,36,36,36,54,36,42]⟩
      [0xfedcba98765432104521] (by decide +kernel)
  · exact via ⟨11,11,[18,12,12,12,12,0,18,12,12,18,12,12,18,24,12,12]⟩
      [0x1fedcba98765432104521,
       0xfedcba98765432108033] (by decide +kernel)
  · exact via ⟨3,3,[6,4,4,0,8,4,4,0,0,10,6,8,0,0,2,4]⟩
      [] (by decide +kernel)
  · exact via ⟨7,7,[22,4,12,0,16,4,24,0,10,0,0,0,14,16,6,4]⟩
      [0xfedcba98765432108226,
       0x8fedcba98765432108232] (by decide +kernel)
  · exact via ⟨11,11,[30,12,12,0,24,0,48,12,18,0,12,0,18,24,6,12]⟩
      [0xfedcba98765432102324,
       0x1fedcba98765432108226,
       0x9fedcba98765432108232] (by decide +kernel)
  · exact via ⟨5,5,[12,6,6,0,12,6,0,0,6,6,0,6,18,6,6,6]⟩
      [0xefedcba9876543210148c] (by decide +kernel)
  · exact via ⟨71,71,[264,24,114,0,138,24,90,0,96,96,0,42,216,96,42,24]⟩
      [0xffedcba9876543210148c,
       0x1fedcba98765432108072,
       0xfedcba98765432108226,
       0xbfedcba98765432108232] (by decide +kernel)
  · exact via ⟨5,5,[12,6,3,3,6,0,6,0,6,6,6,9,15,9,6,6]⟩
      [0x10fedcba9876543210148c,
       0xfedcba98765432102324,
       0x2fedcba98765432108072,
       0x1fedcba98765432108226,
       0xcfedcba98765432108232] (by decide +kernel)
  · exact via ⟨1,1,[6,0,0,0,6,0,0,0,0,6,0,0,0,0,0,0]⟩
      [] (by decide +kernel)
  · exact via ⟨1,1,[4,0,4,0,0,0,2,0,2,2,0,0,2,2,0,0]⟩
      [0xfedcba98765432108033,
       0x4fedcba98765432108072,
       0xefedcba98765432108232,
       0x1fedcba98765432109032] (by decide +kernel)
  · exact via ⟨5,5,[12,3,6,3,6,0,6,6,3,15,9,9,6,3,6,6]⟩
      [0xfedcba98765432102324,
       0x1fedcba98765432108033,
       0x5fedcba98765432108072,
       0x2fedcba98765432109032] (by decide +kernel)

theorem merge2048
    (h2016 : Frontier rows2016) : Frontier rows2048 := by
  refine extend ?_ links2048
  unfold ext2048
  refine put (fetch h2016 0 rfl) ?_
  refine put (fetch h2016 9 rfl) ?_
  refine put (fetch h2016 11 rfl) ?_
  refine put (fetch h2016 26 rfl) ?_
  refine put (fetch h2016 31 rfl) ?_
  exact noItems

end Eight.Table
