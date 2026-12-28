module

public import Lemma040.EightTable

@[expose] public section

namespace Eight.Table
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 12000000

def ext1408 : List Pos := []

theorem links1408 : Linked ext1408 rows1408 := by
  unfold rows1408
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, True.intro⟩
  · exact via ⟨0,6,[4,2,4,2,2,0,2,2,2,0,0,2,0,0,0,0]⟩
      [] (by decide +kernel)
  · exact via ⟨0,6,[4,3,2,1,2,2,1,1,2,2,2,0,0,0,0,0]⟩
      [] (by decide +kernel)
  · exact via ⟨0,5,[3,2,2,1,1,1,1,1,2,2,2,0,0,0,0,0]⟩
      [] (by decide +kernel)
  · exact via ⟨0,6,[4,3,3,2,1,1,1,1,2,2,2,0,0,0,0,0]⟩
      [] (by decide +kernel)
  · exact via ⟨0,6,[4,2,3,1,1,1,2,2,2,2,2,0,0,0,0,0]⟩
      [] (by decide +kernel)
  · exact via ⟨0,5,[3,3,2,1,2,2,1,1,1,1,1,0,0,0,0,0]⟩
      [] (by decide +kernel)
  · exact via ⟨0,6,[4,3,3,1,2,2,2,2,1,1,1,0,0,0,0,0]⟩
      [] (by decide +kernel)
  · exact via ⟨0,5,[3,2,3,1,1,1,2,2,1,1,1,0,0,0,0,0]⟩
      [] (by decide +kernel)
  · exact via ⟨0,6,[4,3,4,2,1,1,2,2,1,1,1,0,0,0,0,0]⟩
      [] (by decide +kernel)
  · exact via ⟨0,5,[3,3,2,1,2,2,1,1,1,1,1,0,0,0,0,0]⟩
      [] (by decide +kernel)
  · exact via ⟨0,5,[3,3,3,2,1,1,1,1,1,1,1,0,0,0,0,0]⟩
      [] (by decide +kernel)
  · exact via ⟨0,6,[4,2,3,1,1,1,2,2,2,2,2,0,0,0,0,0]⟩
      [] (by decide +kernel)
  · exact via ⟨0,5,[3,2,2,1,1,1,1,1,2,2,2,0,0,0,0,0]⟩
      [] (by decide +kernel)
  · exact via ⟨0,5,[3,3,2,1,2,2,1,1,1,1,1,0,0,0,0,0]⟩
      [] (by decide +kernel)
  · exact via ⟨0,6,[4,4,2,2,2,2,0,2,2,0,0,2,0,0,0,0]⟩
      [] (by decide +kernel)
  · exact via ⟨0,5,[2,1,3,1,2,1,1,1,1,2,0,3,0,0,0,0]⟩
      [] (by decide +kernel)
  · exact via ⟨0,6,[0,0,0,0,0,4,2,2,2,4,0,2,2,2,0,2]⟩
      [] (by decide +kernel)
  · exact via ⟨0,4,[0,0,0,0,0,2,1,1,2,1,1,2,1,1,0,2]⟩
      [] (by decide +kernel)
  · exact via ⟨0,3,[1,0,0,0,0,1,1,1,1,1,0,1,1,1,0,1]⟩
      [] (by decide +kernel)
  · exact via ⟨0,4,[1,1,0,0,0,1,1,1,1,1,1,2,1,1,0,2]⟩
      [] (by decide +kernel)
  · exact via ⟨0,6,[0,0,0,0,0,2,4,4,2,2,0,2,2,2,0,2]⟩
      [] (by decide +kernel)
  · exact via ⟨0,5,[0,0,0,0,0,1,3,2,2,1,2,2,2,1,0,2]⟩
      [] (by decide +kernel)
  · exact via ⟨0,5,[1,2,0,0,0,1,1,1,3,3,0,1,1,2,0,2]⟩
      [] (by decide +kernel)
  · exact via ⟨0,4,[2,0,0,0,0,1,1,1,2,1,1,1,1,1,0,2]⟩
      [] (by decide +kernel)
  · exact via ⟨0,4,[1,1,0,0,0,1,1,1,2,1,1,1,1,1,0,2]⟩
      [] (by decide +kernel)
  · exact via ⟨0,4,[1,0,0,0,0,1,2,1,2,1,1,1,1,1,0,2]⟩
      [] (by decide +kernel)
  · exact via ⟨0,4,[1,0,0,0,0,1,1,2,2,1,1,1,1,1,0,2]⟩
      [] (by decide +kernel)
  · exact via ⟨0,4,[1,0,0,0,0,1,1,1,2,1,1,1,2,1,0,2]⟩
      [] (by decide +kernel)
  · exact via ⟨0,6,[0,0,0,0,0,4,2,2,2,4,0,2,0,2,2,2]⟩
      [] (by decide +kernel)
  · exact via ⟨0,5,[2,0,0,0,0,1,1,0,2,3,2,2,1,1,1,2]⟩
      [] (by decide +kernel)
  · exact via ⟨0,4,[2,0,0,0,0,1,2,1,1,1,0,2,0,1,2,1]⟩
      [] (by decide +kernel)
  · exact via ⟨0,6,[0,0,0,0,0,2,4,2,2,4,0,2,0,2,2,2]⟩
      [] (by decide +kernel)

theorem merge1408 : Frontier rows1408 := by
  refine extend ?_ links1408
  unfold ext1408
  exact noItems

end Eight.Table
