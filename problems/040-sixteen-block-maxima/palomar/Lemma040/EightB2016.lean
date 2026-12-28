module

public import Lemma040.EightTable

@[expose] public section

namespace Eight.Table
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 12000000

def ext2016 : List Pos := [⟨3,[33216,36352,61440,4673,9282,17026,6402,32783,18516,10373,8984]⟩,
  ⟨3,[33216,36352,61440,4673,9282,17026,6402,32783,18516,10373,8996]⟩,
  ⟨3,[33216,36352,61440,4673,9282,17026,6402,32783,18516,10373,32819]⟩]

theorem links2016 : Linked ext2016 rows2016 := by
  unfold rows2016
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, True.intro⟩
  · exact via ⟨11,11,[18,18,18,6,6,0,18,12,12,12,12,18,18,18,24,18]⟩
      [0x1e79b8cad65432f01498,
       0x11e79b8cad65432f014a4,
       0xfedcba98765432102318,
       0x1fedcba98765432102324,
       0x2fedcba98765432108033] (by decide +kernel)
  · exact via ⟨19,19,[48,0,36,0,30,0,24,24,36,36,0,24,54,18,0,30]⟩
      [] (by decide +kernel)
  · exact via ⟨5,5,[6,0,6,6,0,0,0,0,0,0,0,0,18,24,24,12]⟩
      [] (by decide +kernel)
  · exact via ⟨16,16,[12,15,18,18,12,0,12,0,21,12,24,27,36,45,39,33]⟩
      [0xfedcba987654321028a1] (by decide +kernel)
  · exact via ⟨6,6,[3,7,7,7,5,0,5,5,7,7,5,8,12,15,16,12]⟩
      [0x1fedcba987654321028a1,
       0xfedcba98765432104521] (by decide +kernel)
  · exact via ⟨1,1,[2,2,2,0,0,0,0,0,2,2,0,2,4,2,2,0]⟩
      [0xfedcba98765432104868,
       0x3fedcba98765432108292] (by decide +kernel)
  · exact via ⟨5,5,[9,6,6,6,6,0,6,0,6,6,6,3,12,12,9,6]⟩
      [0xfedcba987654321028a1,
       0x1fedcba98765432104868,
       0x4fedcba98765432108292] (by decide +kernel)
  · exact via ⟨5,5,[6,0,0,9,0,0,9,6,12,0,0,9,15,9,12,15]⟩
      [0xfedcba98765432102324] (by decide +kernel)
  · exact via ⟨22,22,[30,21,18,18,18,0,18,30,33,18,18,27,48,45,51,45]⟩
      [0x1fedcba98765432102324,
       0xfedcba98765432104868] (by decide +kernel)
  · exact via ⟨1,1,[1,1,1,1,1,0,1,1,1,1,1,1,2,2,3,2]⟩
      [0x2fedcba98765432102324,
       0xfedcba987654321028a1] (by decide +kernel)
  · exact via ⟨3,3,[8,0,10,14,0,0,4,2,0,0,6,0,0,8,4,0]⟩
      [] (by decide +kernel)
  · exact via ⟨1,1,[2,1,1,2,1,0,2,1,1,1,2,1,1,2,1,1]⟩
      [0xfedcba98765432102324] (by decide +kernel)
  · exact via ⟨1,1,[0,6,3,3,0,0,0,0,3,0,0,0,0,0,3,0]⟩
      [] (by decide +kernel)
  · exact via ⟨1,1,[0,6,3,3,0,0,0,0,0,0,0,3,0,3,0,0]⟩
      [] (by decide +kernel)
  · exact via ⟨1,1,[0,0,3,3,0,3,0,0,0,0,0,0,0,3,3,3]⟩
      [] (by decide +kernel)
  · exact via ⟨1,1,[0,0,3,3,0,3,0,0,0,0,0,0,0,3,3,3]⟩
      [] (by decide +kernel)
  · exact via ⟨8,8,[12,21,0,15,15,12,33,24,15,3,9,0,0,0,0,0]⟩
      [0x3fedcba9876543210a881,
       0x2fedcba9876543210c501] (by decide +kernel)
  · exact via ⟨1,1,[0,0,3,3,0,0,0,0,0,0,0,3,0,3,0,6]⟩
      [] (by decide +kernel)
  · exact via ⟨1,1,[0,0,3,3,0,0,0,0,3,0,0,0,0,0,3,6]⟩
      [] (by decide +kernel)
  · exact via ⟨8,8,[12,0,0,15,15,12,33,9,0,3,24,0,0,15,0,21]⟩
      [0xfedcba98765432102883,
       0x1fedcba98765432104503] (by decide +kernel)
  · exact via ⟨19,19,[48,24,54,60,18,48,24,0,18,18,0,18,0,0,0,24]⟩
      [0x3fedcba98765432101492,
       0x1fedcba98765432102883,
       0x2fedcba98765432104503,
       0x5fedcba98765432106308,
       0x4fedcba98765432106844,
       0xfedcba98765432109490,
       0x7fedcba9876543210a881,
       0x6fedcba9876543210c501] (by decide +kernel)
  · exact via ⟨1,1,[2,0,0,4,0,0,2,0,0,4,2,2,0,2,2,0]⟩
      [0xfedcba98765432108226] (by decide +kernel)
  · exact via ⟨11,11,[24,6,30,36,0,6,12,0,6,0,18,12,0,24,12,6]⟩
      [0x1fedcba98765432108226] (by decide +kernel)
  · exact via ⟨1,1,[2,0,0,4,0,0,6,4,2,0,2,0,0,0,0,0]⟩
      [] (by decide +kernel)
  · exact via ⟨2,2,[0,3,0,6,0,3,6,0,0,0,3,0,3,9,6,3]⟩
      [0x3fedcba98765432108226] (by decide +kernel)
  · exact via ⟨5,5,[6,6,12,6,0,6,6,0,6,0,0,0,12,18,12,6]⟩
      [0x3fedcba98765432104a48] (by decide +kernel)
  · exact via ⟨79,79,[204,96,72,96,72,0,186,6,108,6,90,72,210,192,72,96]⟩
      [0xfedcba98765432102324,
       0x1fedcba98765432104868,
       0x2fedcba987654321048c8,
       0x3fedcba98765432104a44,
       0x4fedcba98765432104a48,
       0x5fedcba98765432108226] (by decide +kernel)
  · exact via ⟨3,3,[4,4,6,6,0,4,0,0,0,4,0,2,6,8,10,4]⟩
      [] (by decide +kernel)
  · exact via ⟨1,1,[2,0,4,0,0,0,4,0,0,2,2,0,0,4,2,0]⟩
      [0x1fedcba9876543210806a] (by decide +kernel)
  · exact via ⟨9,9,[20,8,26,18,0,0,0,0,12,12,16,22,0,12,6,8]⟩
      [0x1fedcba98765432104868,
       0x2fedcba9876543210806a] (by decide +kernel)
  · exact via ⟨7,7,[16,12,10,10,8,0,0,2,8,8,10,16,10,8,8,12]⟩
      [0x1fedcba98765432102344,
       0xfedcba98765432102348,
       0x2fedcba98765432104868] (by decide +kernel)
  · exact via ⟨17,17,[30,21,21,15,15,9,0,15,15,42,15,33,36,15,33,21]⟩
      [0x2fedcba98765432102344,
       0x1fedcba98765432102348,
       0x3fedcba98765432104868,
       0xfedcba9876543210804b,
       0x4fedcba9876543210806a] (by decide +kernel)

theorem merge2016
    (h1984 : Frontier rows1984) : Frontier rows2016 := by
  refine extend ?_ links2016
  unfold ext2016
  refine put (fetch h1984 25 rfl) ?_
  refine put (fetch h1984 30 rfl) ?_
  refine put (fetch h1984 31 rfl) ?_
  exact noItems

end Eight.Table
