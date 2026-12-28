module

public import Lemma040.EightTable

@[expose] public section

namespace Eight.Table
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 12000000

def ext1952 : List Pos := [⟨3,[33216,36352,61440,4673,9282,17026,6402,10369,17665,18536,5272,9008,18516]⟩,
  ⟨3,[33216,36352,61440,4673,9282,17026,6402,10369,17665,18536,5272,9008,8972]⟩]

theorem links1952 : Linked ext1952 rows1952 := by
  unfold rows1952
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, True.intro⟩
  · exact via ⟨0,5,[1,1,0,1,1,1,1,1,1,1,1,1,2,1,1,1]⟩
      [0x1fedcba9876543210230c,
       0xfedcba98765432104854] (by decide +kernel)
  · exact via ⟨0,21,[4,4,4,5,4,1,5,4,4,4,4,5,4,4,5,4]⟩
      [0x8e0abc1f7654329d8033] (by decide +kernel)
  · exact via ⟨0,10,[1,1,1,3,3,1,2,2,2,2,2,2,2,2,2,3]⟩
      [0xfedcba9876543210800f,
       0x18e0abc1f7654329d8033] (by decide +kernel)
  · exact via ⟨0,5,[1,1,0,2,1,1,1,1,1,1,1,1,1,1,1,1]⟩
      [0xfedcba98765432104854] (by decide +kernel)
  · exact via ⟨0,32,[6,6,7,7,4,4,7,7,6,6,7,7,7,6,7,6]⟩
      [0x3fedcba98765432102330] (by decide +kernel)
  · exact via ⟨0,21,[4,4,4,5,4,1,5,4,4,4,4,5,4,4,5,4]⟩
      [0xfedcba987654321014a4,
       0x4fedcba98765432102330] (by decide +kernel)
  · exact via ⟨0,8,[1,1,1,1,1,1,2,2,1,2,2,2,2,2,2,3]⟩
      [0xfedcba9876543210230c,
       0x2fedcba98765432102318,
       0x5fedcba98765432102330,
       0x8e0abc1f7654329d800f,
       0x28e0abc1f7654329d801b,
       0x58e0abc1f7654329d8033] (by decide +kernel)
  · exact via ⟨0,21,[4,4,4,5,1,4,4,5,4,4,5,4,5,4,4,4]⟩
      [0xfedcba98765432104854,
       0x68e0abc1f7654329d8033] (by decide +kernel)
  · exact via ⟨0,9,[2,2,1,2,1,1,2,2,1,1,2,2,2,4,2,2]⟩
      [0xfedcba987654321014a4,
       0x1fedcba98765432104854,
       0x78e0abc1f7654329d8033] (by decide +kernel)
  · exact via ⟨0,9,[1,2,1,2,1,2,2,2,1,2,2,2,2,2,2,2]⟩
      [0x8e0abc1f7654329d230c,
       0x8fedcba98765432102330,
       0x2fedcba98765432104854,
       0xfedcba9876543210800f,
       0x88e0abc1f7654329d8033] (by decide +kernel)
  · exact via ⟨0,13,[2,2,1,3,2,2,3,3,2,2,3,3,3,4,3,4]⟩
      [0xfedcba987654321014a4,
       0x18e0abc1f7654329d230c,
       0x9fedcba98765432102330,
       0x3fedcba98765432104854,
       0x1fedcba9876543210800f,
       0x98e0abc1f7654329d8033] (by decide +kernel)
  · exact via ⟨0,11,[2,2,1,2,1,2,3,2,2,2,2,3,3,3,3,3]⟩
      [0xfedcba9876523410148c,
       0xfedcba98765432101498,
       0xfedcba987632541014a4,
       0xfedcba987634521014b0,
       0xfecdb9a786523401230c,
       0xfecdb9a7865432012318,
       0xfecdb9a7863254012324,
       0xfecdb9a7863452012330,
       0x7b0de91f865234ca800f,
       0x7b0de91f865432ca801b,
       0x7b0de91f863254ca8027,
       0x7b0de91f863452ca8033] (by decide +kernel)
  · exact via ⟨0,9,[2,2,1,1,1,1,2,2,2,2,2,2,2,2,2,2]⟩
      [0xfcdeab9867425301148c,
       0xfcdeab98674523011494,
       0xfcdeab98674532011498,
       0xfcdeab986754230114a4,
       0xfcdeab986754320114a8,
       0xfcdeab986753420114b0,
       0xfdec9ab678425301230c,
       0xfdec9ab6784523012314,
       0xfdec9ab6784532012318,
       0xfdec9ab6785423012324,
       0xfdec9ab6785432012328,
       0xfdec9ab6785342012330,
       0xfedcba9876425310484c,
       0xfedcba98764523104854,
       0xfedcba98764532104858,
       0xfedcba98765423104864,
       0xfedcba98765432104868,
       0xfedcba98765342104870,
       0x60c91da78f4253eb800f,
       0x60c91da78f4523eb8017,
       0x60c91da78f4532eb801b,
       0x60c91da78f5423eb8027,
       0x60c91da78f5432eb802b,
       0x60c91da78f5342eb8033] (by decide +kernel)
  · exact via ⟨0,42,[12,5,7,12,7,5,9,9,10,10,5,9,9,10,10,6]⟩
      [] (by decide +kernel)
  · exact via ⟨0,56,[12,10,10,14,10,4,13,13,16,13,6,13,13,13,12,10]⟩
      [0xfedcba98765432104521] (by decide +kernel)
  · exact via ⟨0,24,[5,5,3,6,3,3,5,5,6,6,5,5,5,6,5,5]⟩
      [0xfedcba98765432104854] (by decide +kernel)
  · exact via ⟨0,12,[2,2,2,4,3,2,2,2,3,2,2,2,2,2,3,2]⟩
      [] (by decide +kernel)
  · exact via ⟨0,46,[7,9,9,12,9,5,10,9,14,9,7,10,9,9,9,9]⟩
      [0xfedcba98765432104521] (by decide +kernel)
  · exact via ⟨0,24,[2,5,4,4,4,4,5,5,6,5,6,5,5,5,6,5]⟩
      [0xfedcba9876543210801b] (by decide +kernel)
  · exact via ⟨0,70,[12,15,14,14,8,8,17,9,12,15,24,17,15,15,14,15]⟩
      [0x3fedcba98765432102318,
       0x1fedcba9876543210801b] (by decide +kernel)
  · exact via ⟨0,51,[8,11,9,9,6,6,12,11,11,11,14,12,11,11,12,11]⟩
      [0x4fedcba98765432102318,
       0x1fedcba98765432102330,
       0xfedcba9876543210800f,
       0x2fedcba9876543210801b] (by decide +kernel)
  · exact via ⟨0,12,[2,2,2,4,2,3,2,2,3,2,3,2,2,2,2,2]⟩
      [] (by decide +kernel)
  · exact via ⟨0,34,[5,7,5,10,5,5,7,8,11,5,8,7,8,5,5,7]⟩
      [0xfedcba98765432102330] (by decide +kernel)
  · exact via ⟨0,46,[7,9,5,12,9,9,9,9,9,10,14,9,9,10,7,9]⟩
      [0xfedcba98765432104505] (by decide +kernel)
  · exact via ⟨0,36,[7,8,4,9,4,5,8,8,7,8,11,8,8,8,7,8]⟩
      [0xfedcba98765432102330] (by decide +kernel)
  · exact via ⟨0,11,[2,2,1,3,2,2,2,2,3,2,2,2,2,2,3,2]⟩
      [0x4fedcba98765432104854] (by decide +kernel)
  · exact via ⟨0,9,[2,1,1,2,1,2,2,2,2,2,2,2,2,2,2,2]⟩
      [0x5fedcba98765432104854,
       0xfedcba9876543210801b] (by decide +kernel)
  · exact via ⟨0,5,[1,1,1,1,0,1,1,1,1,1,2,1,1,1,1,1]⟩
      [0xfedcba98765432102330,
       0x6fedcba98765432104854] (by decide +kernel)
  · exact via ⟨0,9,[2,2,1,2,1,1,2,2,2,2,2,2,2,2,2,2]⟩
      [0xfedcba987654321014a4,
       0x1fedcba98765432102330,
       0x7fedcba98765432104854] (by decide +kernel)
  · exact via ⟨0,24,[2,5,4,4,4,4,5,5,6,5,6,5,5,5,6,5]⟩
      [0x4fedcba9876543210802b] (by decide +kernel)
  · exact via ⟨0,48,[14,8,2,10,8,8,11,11,10,13,8,11,11,13,8,8]⟩
      [0xfedcba987654321014a4,
       0x1fedcba98765432104505,
       0x9fedcba98765432104854] (by decide +kernel)
  · exact via ⟨0,30,[8,5,4,6,2,4,7,7,6,7,8,7,7,7,6,7]⟩
      [0xfedcba98765432102330,
       0xafedcba98765432104854] (by decide +kernel)

theorem merge1952
    (h1920 : Frontier rows1920) : Frontier rows1952 := by
  refine extend ?_ links1952
  unfold ext1952
  refine put (fetch h1920 29 rfl) ?_
  refine put (fetch h1920 31 rfl) ?_
  exact noItems

end Eight.Table
