module

public import Lemma040.EightTable

@[expose] public section

namespace Eight.Table
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 12000000

def ext1984 : List Pos := [⟨3,[33216,36352,61440,4673,9282,17026,6402,10369,17665]⟩,
  ⟨3,[33216,36352,61440,4673,9282,17026,6402,10369,5272,18536,8972,18516]⟩,
  ⟨3,[33216,36352,61440,4673,9282,17026,6402,10369,5272,18536,8972,9008]⟩,
  ⟨3,[33216,36352,61440,4673,9282,17026,6402,10369,5272,18536,8972,5284]⟩]

theorem links1984 : Linked ext1984 rows1984 := by
  unfold rows1984
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, True.intro⟩
  · exact via ⟨0,9,[2,2,1,2,1,1,2,2,2,2,2,2,2,2,2,2]⟩
      [0x3fedcba987654321014a4,
       0x2fedcba98765432102330,
       0x1fedcba98765432104854] (by decide +kernel)
  · exact via ⟨0,5,[1,1,0,1,1,1,1,1,1,1,2,1,1,1,1,1]⟩
      [0xfedcba9876543210230c] (by decide +kernel)
  · exact via ⟨0,9,[2,2,1,2,1,2,2,2,2,1,2,2,2,2,2,2]⟩
      [0x1fedcba9876543210230c,
       0xfedcba98765432102330] (by decide +kernel)
  · exact via ⟨0,70,[12,15,8,8,14,14,9,17,12,15,14,15,17,15,24,15]⟩
      [0x9e17baf0c65432d82328,
       0xfedcba9876543210802b] (by decide +kernel)
  · exact via ⟨0,51,[8,11,6,6,9,9,11,12,11,11,12,11,12,11,14,11]⟩
      [0x3fedcba9876543210230c,
       0x19e17baf0c65432d82328,
       0x1fedcba9876543210802b,
       0xfedcba98765432108033] (by decide +kernel)
  · exact via ⟨0,16,[2,3,2,2,2,2,3,4,3,3,4,4,4,4,5,5]⟩
      [0x4fedcba9876543210230c,
       0x29e17baf0c65432d82328,
       0xfedcba98765432102330,
       0x49e17baf0c65432d8800f,
       0x2fedcba9876543210802b,
       0x9e17baf0c65432d88033] (by decide +kernel)
  · exact via ⟨0,30,[6,7,2,4,6,4,7,7,8,5,6,7,7,7,8,7]⟩
      [0xfedcba987654321014a4,
       0x59e17baf0c65432d8800f] (by decide +kernel)
  · exact via ⟨0,28,[6,7,0,4,4,4,7,7,10,4,6,7,7,6,6,7]⟩
      [0x1fedcba987654321014a4,
       0xfedcba98765432104854,
       0x69e17baf0c65432d8800f] (by decide +kernel)
  · exact via ⟨0,56,[10,13,4,12,8,8,13,13,14,9,14,13,13,13,14,13]⟩
      [0x2fedcba987654321014a4,
       0x7fedcba9876543210230c,
       0x9e17baf0c65432d82330,
       0x79e17baf0c65432d8800f,
       0xfedcba98765432108033] (by decide +kernel)
  · exact via ⟨0,22,[4,5,2,4,4,2,5,5,4,5,6,5,5,5,6,5]⟩
      [0x3fedcba987654321014a4,
       0x8fedcba9876543210230c,
       0x19e17baf0c65432d82330,
       0x89e17baf0c65432d8800f,
       0x1fedcba98765432108033] (by decide +kernel)
  · exact via ⟨0,111,[22,25,9,21,18,12,25,27,22,25,27,25,27,25,31,25]⟩
      [0x4fedcba987654321014a4,
       0x9fedcba9876543210230c,
       0x19e17baf0c65432d82328,
       0x29e17baf0c65432d82330,
       0xfedcba98765432104854,
       0x99e17baf0c65432d8800f,
       0x1fedcba9876543210802b,
       0x2fedcba98765432108033] (by decide +kernel)
  · exact via ⟨0,33,[7,7,3,6,6,3,7,9,7,7,9,7,9,7,7,7]⟩
      [0xf8679abecd243510230c,
       0xf8679abecd2345102314,
       0xf8679abecd5432102328,
       0xf8679abecd5342102330,
       0xfedcba9876243510484c,
       0xfedcba98762345104854,
       0xfedcba98765432104868,
       0xfedcba98765342104870,
       0x609c1ad87f2435be800f,
       0x609c1ad87f2345be8017,
       0x609c1ad87f5432be802b,
       0x609c1ad87f5342be8033] (by decide +kernel)
  · exact via ⟨0,9,[2,2,1,1,1,1,2,2,2,2,2,2,2,2,2,2]⟩
      [0xcfedcba98765432104501,
       0xfedcba9876524310148c,
       0xfedcba98765423101494,
       0xfedcba98765432101498,
       0xfedcba987645231014a4,
       0xfedcba987645321014a8,
       0xfedcba987643521014b0,
       0xfecd687a9b524310230c,
       0xfecd687a9b5423102314,
       0xfecd687a9b5432102318,
       0xfecd687a9b4523102324,
       0xfecd687a9b4532102328,
       0xfecd687a9b4352102330,
       0xfa9bced867524310484c,
       0xfa9bced8675423104854,
       0xfa9bced8675432104858,
       0xfa9bced8674523104864,
       0xfa9bced8674532104868,
       0xfa9bced8674352104870,
       0x70db1e986f5243ca800f,
       0x70db1e986f5423ca8017,
       0x70db1e986f5432ca801b,
       0x70db1e986f4523ca8027,
       0x70db1e986f4532ca802b,
       0x70db1e986f4352ca8033] (by decide +kernel)
  · exact via ⟨2,2,[6,3,6,0,0,0,3,3,6,3,0,3,3,3,0,3]⟩
      [] (by decide +kernel)
  · exact via ⟨1,1,[1,1,3,0,0,0,1,1,0,3,1,1,1,3,4,1]⟩
      [] (by decide +kernel)
  · exact via ⟨14,14,[27,18,24,6,6,15,18,18,24,24,0,18,18,24,27,18]⟩
      [0xfedcba9876543210148c,
       0x1fedcba98765432101494] (by decide +kernel)
  · exact via ⟨3,3,[8,0,14,10,0,0,0,2,4,4,6,8,0,0,0,0]⟩
      [] (by decide +kernel)
  · exact via ⟨23,23,[45,27,27,27,12,0,27,36,30,57,36,45,27,12,27,27]⟩
      [0x1fedcba98765432102324,
       0xfedcba98765432104868] (by decide +kernel)
  · exact via ⟨10,10,[15,12,18,12,12,0,12,12,6,18,12,21,12,12,15,12]⟩
      [0x2fedcba98765432102324,
       0xfedcba98765432104521] (by decide +kernel)
  · exact via ⟨4,4,[18,0,6,9,6,0,6,0,3,6,3,6,6,0,6,0]⟩
      [] (by decide +kernel)
  · exact via ⟨2,2,[4,1,0,2,0,0,4,1,3,4,1,4,4,3,4,7]⟩
      [0x1fedcba9876543210148c,
       0xfedcba98765432101498,
       0x4fedcba98765432102324] (by decide +kernel)
  · exact via ⟨31,31,[24,24,42,36,24,0,36,36,42,60,42,60,48,24,54,60]⟩
      [0x5fedcba98765432102324,
       0xfedcba98765432104521] (by decide +kernel)
  · exact via ⟨16,16,[33,21,18,21,18,0,30,18,3,33,24,24,15,21,21,24]⟩
      [0x6fedcba98765432102324,
       0x1fedcba98765432104521,
       0xfedcba98765432105504] (by decide +kernel)
  · exact via ⟨1,1,[3,2,0,0,2,0,2,1,1,2,1,1,2,1,1,2]⟩
      [0x7fedcba98765432102324,
       0xfedcba98765432104868] (by decide +kernel)
  · exact via ⟨11,11,[30,12,12,12,12,0,18,12,12,18,12,12,18,12,12,12]⟩
      [0x1fedcba98765432104868] (by decide +kernel)
  · exact via ⟨29,29,[51,42,33,15,24,0,42,33,30,57,42,42,42,48,51,42]⟩
      [0x6fedcba9876543210148c,
       0xfedcba98765432101498,
       0x9fedcba98765432102324,
       0x2fedcba98765432104868,
       0x1fedcba98765432108033] (by decide +kernel)
  · exact via ⟨4,4,[12,6,9,0,0,0,6,6,6,6,3,6,6,6,3,6]⟩
      [0xfedcba98765432102318] (by decide +kernel)
  · exact via ⟨2,2,[6,3,3,0,0,0,3,3,3,3,0,3,3,3,3,3]⟩
      [0xfedcba98765432101494,
       0x1fedcba98765432102318] (by decide +kernel)
  · exact via ⟨2,2,[6,3,3,0,0,0,3,3,3,3,0,3,3,3,3,3]⟩
      [0x1fedcba98765432101494,
       0x2fedcba98765432102318] (by decide +kernel)
  · exact via ⟨2,2,[6,3,6,0,0,0,3,3,0,3,0,3,3,3,6,3]⟩
      [0xfedcba98765432102312,
       0x3fedcba98765432102318,
       0x1fedcba9876543210a310] (by decide +kernel)
  · exact via ⟨2,2,[3,3,6,0,0,0,3,3,3,3,0,3,3,3,6,3]⟩
      [0x4fedcba98765432102318,
       0xfedcba98765432108033] (by decide +kernel)
  · exact via ⟨7,7,[12,12,12,0,6,0,10,10,4,10,4,10,10,10,22,12]⟩
      [0x51e79b8cad65432f01498,
       0x1e79b8cad65432f014a4,
       0x5fedcba98765432102318,
       0xfedcba98765432102324] (by decide +kernel)

theorem merge1984
    (h1952 : Frontier rows1952) : Frontier rows1984 := by
  refine extend ?_ links1984
  unfold ext1984
  refine put (fetch h1952 12 rfl) ?_
  refine put (fetch h1952 20 rfl) ?_
  refine put (fetch h1952 30 rfl) ?_
  refine put (fetch h1952 31 rfl) ?_
  exact noItems

end Eight.Table
