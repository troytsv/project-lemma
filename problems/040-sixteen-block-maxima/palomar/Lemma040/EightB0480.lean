module

public import Lemma040.EightTable

@[expose] public section

namespace Eight.Table
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 12000000

def ext0480 : List Pos := []

theorem links0480 : Linked ext0480 rows0480 := by
  unfold rows0480
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, True.intro⟩
  · exact via ⟨0,7,[5,2,2,1,1,3,3,1,2,2,2,2,0,0,0,0]⟩
      [] (by decide +kernel)
  · exact via ⟨0,7,[5,2,2,1,1,3,3,1,2,2,2,2,0,0,0,0]⟩
      [] (by decide +kernel)
  · exact via ⟨0,8,[6,2,2,1,1,4,4,2,2,2,2,2,0,0,0,0]⟩
      [] (by decide +kernel)
  · exact via ⟨0,8,[6,2,2,1,1,4,4,2,2,2,2,2,0,0,0,0]⟩
      [] (by decide +kernel)
  · exact via ⟨0,7,[5,2,2,1,1,3,3,1,2,2,2,2,0,0,0,0]⟩
      [] (by decide +kernel)
  · exact via ⟨0,7,[5,2,2,1,1,3,3,1,2,2,2,2,0,0,0,0]⟩
      [] (by decide +kernel)
  · exact via ⟨0,7,[5,2,2,1,1,3,3,1,2,2,2,2,0,0,0,0]⟩
      [] (by decide +kernel)
  · exact via ⟨0,8,[6,2,2,1,1,4,4,2,2,2,2,2,0,0,0,0]⟩
      [] (by decide +kernel)
  · exact via ⟨0,6,[4,2,2,1,1,2,3,1,1,1,2,2,0,0,0,0]⟩
      [] (by decide +kernel)
  · exact via ⟨0,4,[2,2,2,1,1,0,2,0,2,0,0,0,2,0,0,0]⟩
      [] (by decide +kernel)
  · exact via ⟨0,7,[3,4,0,0,0,2,5,2,2,2,1,1,4,0,0,0]⟩
      [] (by decide +kernel)
  · exact via ⟨0,7,[3,2,2,0,0,2,5,2,2,2,1,1,4,0,0,0]⟩
      [] (by decide +kernel)
  · exact via ⟨0,6,[4,2,0,0,0,4,2,2,2,2,2,0,2,0,0,0]⟩
      [] (by decide +kernel)
  · exact via ⟨0,4,[1,0,0,0,0,0,1,1,1,2,2,2,1,0,1,2]⟩
      [] (by decide +kernel)
  · exact via ⟨0,8,[0,0,0,0,1,1,2,2,2,2,2,4,2,2,4,6]⟩
      [] (by decide +kernel)
  · exact via ⟨0,6,[2,2,0,0,1,1,2,4,0,2,0,2,2,0,2,2]⟩
      [] (by decide +kernel)
  · exact via ⟨0,5,[1,0,0,0,1,1,2,3,0,1,2,2,2,0,1,2]⟩
      [] (by decide +kernel)
  · exact via ⟨0,7,[4,0,0,0,0,0,4,0,2,1,1,5,2,2,2,3]⟩
      [] (by decide +kernel)
  · exact via ⟨0,5,[2,0,0,0,0,0,1,1,2,1,1,3,1,1,2,3]⟩
      [] (by decide +kernel)
  · exact via ⟨0,5,[1,1,0,0,0,0,1,1,2,1,1,3,1,1,2,3]⟩
      [] (by decide +kernel)
  · exact via ⟨0,7,[2,0,0,0,0,0,4,0,2,3,1,5,2,2,2,3]⟩
      [] (by decide +kernel)
  · exact via ⟨0,5,[1,0,0,0,0,0,1,1,2,2,1,3,1,1,2,3]⟩
      [] (by decide +kernel)
  · exact via ⟨0,6,[2,0,0,0,1,1,2,4,0,2,2,2,0,2,2,2]⟩
      [] (by decide +kernel)
  · exact via ⟨0,5,[1,0,0,0,1,1,2,3,0,1,0,2,2,2,1,2]⟩
      [] (by decide +kernel)
  · exact via ⟨1,1,[3,0,0,0,0,0,0,0,3,3,0,3,3,0,3,0]⟩
      [] (by decide +kernel)
  · exact via ⟨1,1,[2,0,0,0,0,0,2,2,0,2,2,2,2,2,2,4]⟩
      [0xbfedcba98765432101340,
       0xbfba9edc8675432101380,
       0xafedcba98765432101580,
       0x9fedcba98765432101882,
       0x9fedcba98765431201884,
       0x9fedcba98765413201888,
       0x8fedcba98765432101c80,
       0xafba9edc8675432102340,
       0x7fedcba98765432102841,
       0x6fedcba98765432102881,
       0x5fedcba98765432102882,
       0x5fedcba98765431202884,
       0x5fedcba98765413202888,
       0x4fedcba98765432102a40,
       0x3fedcba98765432102a80,
       0x2fedcba98765432102c80,
       0x1fedcba98765432103880,
       0x9fba9edc8675432104242,
       0x9fba9edc8675431204244,
       0x9fba9edc8675413204248,
       0x6fba9edc8675432104441,
       0x5fba9edc8675432104442,
       0x5fba9edc8675431204444,
       0x5fba9edc8675413204448,
       0x7fba9edc8675432104481,
       0x1fba9edc8675432104640,
       0x3fba9edc8675432105440,
       0x4fba9edc8675432105480,
       0x8fba9edc8675432106240,
       0x2fba9edc8675432106440,
       0xfba9edc8674532101330] (by decide +kernel)
  · exact via ⟨0,6,[1,1,0,0,0,0,2,2,2,2,0,2,4,2,2,2]⟩
      [] (by decide +kernel)
  · exact via ⟨0,4,[0,0,0,0,2,2,2,2,0,0,0,2,0,2,0,2]⟩
      [] (by decide +kernel)
  · exact via ⟨0,7,[1,1,2,0,0,0,2,2,2,1,1,5,2,2,2,3]⟩
      [] (by decide +kernel)
  · exact via ⟨0,7,[1,1,0,0,0,0,2,2,2,3,1,5,2,2,2,3]⟩
      [] (by decide +kernel)
  · exact via ⟨0,7,[0,0,0,0,1,1,2,2,1,2,2,3,2,2,3,5]⟩
      [] (by decide +kernel)
  · exact via ⟨1,1,[0,0,0,0,0,0,3,3,0,3,0,3,3,0,3,6]⟩
      [] (by decide +kernel)

theorem merge0480 : Frontier rows0480 := by
  refine extend ?_ links0480
  unfold ext0480
  exact noItems

end Eight.Table
