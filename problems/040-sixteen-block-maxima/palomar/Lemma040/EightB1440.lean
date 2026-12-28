module

public import Lemma040.EightTable

@[expose] public section

namespace Eight.Table
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 12000000

def ext1440 : List Pos := [⟨4,[33184,33216,36352,61440,4737,8834,17153]⟩,
  ⟨14,[15,23,225,1793,2338,2372,312]⟩,
  ⟨14,[15,51,197,785,1108,1410,2340]⟩,
  ⟨14,[35136,49536,36352,61440,4865,10369,17473,18946]⟩,
  ⟨14,[15,51,197,1793,344,2340,402]⟩,
  ⟨14,[15,51,197,1793,344,2340,418]⟩,
  ⟨14,[15,51,197,1793,344,2340,424]⟩,
  ⟨14,[15,51,197,1793,344,2340,450]⟩,
  ⟨14,[15,51,197,1793,344,2340,564]⟩,
  ⟨14,[15,51,197,1793,344,2340,596]⟩,
  ⟨14,[15,51,197,1793,344,2340,610]⟩,
  ⟨14,[15,51,197,1793,344,2340,616]⟩,
  ⟨14,[15,51,197,1793,344,2340,660]⟩,
  ⟨14,[15,51,197,1793,344,2340,680]⟩,
  ⟨14,[15,51,197,1793,344,2340,834]⟩,
  ⟨14,[15,51,197,1793,344,2340,898]⟩,
  ⟨14,[15,51,197,1793,344,2340,1556]⟩,
  ⟨14,[15,51,197,1793,344,2340,2434]⟩,
  ⟨14,[15,51,197,1793,344,2340,2580]⟩,
  ⟨14,[35104,33216,36352,61440,4865,8800,10369,4768]⟩,
  ⟨14,[35104,33216,36352,61440,4865,8800,10369,5280]⟩,
  ⟨14,[35104,33216,36352,61440,4865,8800,10369,6209]⟩,
  ⟨14,[35104,33216,36352,61440,4865,8800,10369,6210]⟩,
  ⟨14,[35104,33216,36352,61440,4865,8800,10369,6336]⟩,
  ⟨14,[35104,33216,36352,61440,4865,8800,10369,7232]⟩,
  ⟨14,[35104,33216,36352,61440,4865,8800,10369,8962]⟩,
  ⟨14,[35104,33216,36352,61440,4865,8800,10369,9473]⟩,
  ⟨14,[35104,33216,36352,61440,4865,8800,10369,9474]⟩,
  ⟨14,[35104,33216,36352,61440,4865,8800,10369,9536]⟩,
  ⟨14,[35104,33216,36352,61440,4865,8800,10369,9600]⟩,
  ⟨14,[35104,33216,36352,61440,4865,8800,10369,13568]⟩,
  ⟨14,[35104,33216,36352,61440,4865,8800,10369,17056]⟩,
  ⟨14,[35104,33216,36352,61440,4865,8800,10369,17153]⟩,
  ⟨14,[35104,33216,36352,61440,4865,8800,10369,18497]⟩,
  ⟨14,[35104,33216,36352,61440,4865,8800,10369,19008]⟩]

theorem links1440 : Linked ext1440 rows1440 := by
  unfold rows1440
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, True.intro⟩
  · exact via ⟨0,4,[1,0,0,0,0,1,1,1,1,2,1,2,1,1,1,1]⟩
      [] (by decide +kernel)
  · exact via ⟨0,4,[0,0,0,0,0,1,2,2,2,1,0,1,1,1,1,2]⟩
      [] (by decide +kernel)
  · exact via ⟨0,4,[1,0,0,0,0,1,1,1,2,1,1,1,1,1,1,2]⟩
      [] (by decide +kernel)
  · exact via ⟨1,1,[2,0,0,0,0,0,4,2,0,4,2,0,2,4,0,0]⟩
      [0x16fedcba987654321012a0,
       0x17fedcba987654321014a0,
       0x18fedcba98765432101841,
       0x19fedcba98765432101842,
       0x19fedcba98765431201844,
       0x19fedcba98765413201848,
       0x19fedcba98765143201850,
       0x1afedcba987654321018c0,
       0x1bfedcba98765432101c40,
       0x1cfedcba98765432102302,
       0x1cfedcba98765431202304,
       0x1cfedcba98765413202308,
       0x1cfedcba98765143202310,
       0x1dfedcba98765432102501,
       0x1efedcba98765432102502,
       0x1efedcba98765431202504,
       0x1efedcba98765413202508,
       0x1efedcba98765143202510,
       0x1ffedcba98765432102540,
       0x20fedcba98765432102580,
       0x21fedcba98765432103500,
       0x22fedcba987654321042a0,
       0x23fedcba98765432104301,
       0x6b70d91ef86a5432c4380,
       0x24fedcba98765432104841,
       0x25fedcba98765432104a40,
       0x2fedcba98765432104a80,
       0x1fedcba98765432105840,
       0xfedcba98765432106500] (by decide +kernel)
  · exact via ⟨0,5,[2,1,3,1,2,1,1,1,3,0,0,1,2,0,0,0]⟩
      [] (by decide +kernel)
  · exact via ⟨0,6,[4,4,2,2,2,2,2,0,2,0,0,0,2,0,0,0]⟩
      [] (by decide +kernel)
  · exact via ⟨0,5,[0,0,0,3,1,1,3,1,0,3,1,0,2,1,1,1]⟩
      [] (by decide +kernel)
  · exact via ⟨0,5,[0,0,0,3,1,1,3,1,0,2,2,0,1,2,1,1]⟩
      [] (by decide +kernel)
  · exact via ⟨1,1,[0,0,0,2,0,2,0,2,0,0,2,0,0,4,4,4]⟩
      [] (by decide +kernel)
  · exact via ⟨11,11,[0,12,12,12,12,24,0,24,12,6,18,6,0,24,24,30]⟩
      [0xfedcba98765432104861] (by decide +kernel)
  · exact via ⟨5,5,[0,0,6,6,6,12,0,6,6,6,6,6,0,12,12,18]⟩
      [0xfedcba987654320114a1,
       0xfedcba987654321014a2] (by decide +kernel)
  · exact via ⟨5,5,[0,0,6,12,6,6,6,6,6,6,12,6,0,12,6,12]⟩
      [0x1fedcba987654320114a1,
       0x1fedcba987654321014a2,
       0xfedcba98765432014861,
       0xfedcba98765432104862] (by decide +kernel)
  · exact via ⟨5,5,[0,0,0,12,6,6,6,12,6,6,12,6,0,6,6,18]⟩
      [0x5fedcba98765432101490,
       0x5fedcba987645321014a0,
       0x4fedcba98765432102290,
       0x4fedcba987645321022a0,
       0x27d6951a807becf4322310,
       0x27d6951a807bcef4322320,
       0x4fdec876ba95432104450,
       0x4fdec876ba94532104460,
       0x27d96507b1a8ecf4324850,
       0x27d96507b1a8cef4324860,
       0xfedcba98764531022311,
       0xfedcba98764531202312,
       0xfedcba98764532102314,
       0xfedcba98765431022321,
       0xfedcba98765431202322,
       0xfedcba98765432102324,
       0xfdec876ba94531024851,
       0xfdec876ba94531204852,
       0xfdec876ba94532104854,
       0xfdec876ba95431024861,
       0xfdec876ba95431204862,
       0xfdec876ba95432104864] (by decide +kernel)
  · exact via ⟨0,5,[2,1,3,1,2,1,1,1,1,2,0,1,2,0,0,0]⟩
      [] (by decide +kernel)
  · exact via ⟨0,5,[1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]⟩
      [0x12fedcba98765432100192,
       0xffedc7a90436215b80198,
       0x13fedcba987654321001a2,
       0x14fedcba987654321001a8,
       0x15fedcba987654321001c2,
       0x16fedcba98765432100234,
       0x17fedcba98765432100254,
       0x18fedcba98765432100262,
       0x10fedc9b58314a70620264,
       0x19fedcba98765432100268,
       0x1afedcba98765432100294,
       0x1bfedcba987654321002a8,
       0x1cfedcba98765432100342,
       0x1dfedcba98765432100382,
       0x16fedcb9a8765432100434,
       0x17fedcb9a8765432100454,
       0x18fedcb9a8765432100462,
       0x10fedc95b8314a70620464,
       0x19fedcb9a8765432100468,
       0x1afedcb9a8765432100494,
       0x1bfedcb9a87654321004a8,
       0x1cfedcb9a8765432100542,
       0x1dfedcb9a8765432100582,
       0x1efedcba98765432100614,
       0x14fedc1a90b24675380942,
       0x1ffedcba98765432100982,
       0x20fedcba98765432100a14,
       0xa43210ecda9765b8f0a42,
       0x20fedcb9a8765432100c14,
       0xa43210ceda9765b8f0c42,
       0x9fedcba98765432101114,
       0xe43265baf1d8ec7091124,
       0x8fedcba98765432101142,
       0x12108b54f7eadc9631182,
       0xfedcba98765432101214,
       0xfedcb9a8765432101414,
       0x9fecdba98765432102114,
       0xe43625baf1d8ec7092124,
       0x8fecdba98765432102142,
       0x12180b54f7eadc9632182,
       0xfecdba98765432102214,
       0xfecdb9a8765432102414,
       0x9fcedba98765432104114,
       0xe46325baf1d8ec7094124,
       0x8fcedba98765432104142,
       0x12810b54f7eadc9634182,
       0xfcedba98765432104214,
       0xfcedb9a8765432104414,
       0x9cfedba98765432108114,
       0xe64325baf1d8ec7098124,
       0x8cfedba98765432108142,
       0x18210b54f7eadc9638182,
       0xcfedba98765432108214,
       0xcfedb9a8765432108414] (by decide +kernel)
  · exact via ⟨0,6,[4,2,3,1,1,1,2,2,2,2,2,0,0,0,0,0]⟩
      [] (by decide +kernel)
  · exact via ⟨0,6,[4,3,2,1,2,2,1,1,2,2,2,0,0,0,0,0]⟩
      [] (by decide +kernel)
  · exact via ⟨0,7,[5,4,3,2,2,2,1,1,2,2,2,0,0,0,0,0]⟩
      [] (by decide +kernel)
  · exact via ⟨0,5,[3,2,2,1,1,1,1,1,2,2,2,0,0,0,0,0]⟩
      [] (by decide +kernel)
  · exact via ⟨0,5,[3,2,3,1,1,1,2,2,1,1,1,0,0,0,0,0]⟩
      [] (by decide +kernel)
  · exact via ⟨0,5,[3,3,2,1,2,2,1,1,1,1,1,0,0,0,0,0]⟩
      [] (by decide +kernel)
  · exact via ⟨0,5,[3,2,3,1,1,1,2,2,1,1,1,0,0,0,0,0]⟩
      [] (by decide +kernel)
  · exact via ⟨0,5,[3,2,2,1,1,1,1,1,2,2,2,0,0,0,0,0]⟩
      [] (by decide +kernel)
  · exact via ⟨0,6,[4,2,3,1,1,1,2,2,2,2,2,0,0,0,0,0]⟩
      [] (by decide +kernel)
  · exact via ⟨0,5,[3,2,2,1,1,1,1,1,2,2,2,0,0,0,0,0]⟩
      [] (by decide +kernel)
  · exact via ⟨0,5,[3,3,2,1,2,2,1,1,1,1,1,0,0,0,0,0]⟩
      [] (by decide +kernel)
  · exact via ⟨0,7,[5,4,4,2,2,2,2,2,1,1,1,0,0,0,0,0]⟩
      [] (by decide +kernel)
  · exact via ⟨0,5,[3,2,3,1,1,1,2,2,1,1,1,0,0,0,0,0]⟩
      [] (by decide +kernel)
  · exact via ⟨0,5,[3,3,2,1,2,2,1,1,1,1,1,0,0,0,0,0]⟩
      [] (by decide +kernel)
  · exact via ⟨0,6,[4,4,3,2,2,2,1,1,1,1,1,0,0,0,0,0]⟩
      [] (by decide +kernel)
  · exact via ⟨0,5,[3,2,2,1,1,1,1,1,2,2,2,0,0,0,0,0]⟩
      [] (by decide +kernel)
  · exact via ⟨0,5,[3,2,3,1,1,1,2,2,1,1,1,0,0,0,0,0]⟩
      [] (by decide +kernel)

theorem merge1440
    (h0288 : Frontier rows0288)
    (h0704 : Frontier rows0704)
    (h1088 : Frontier rows1088)
    (h1120 : Frontier rows1120)
    (h1408 : Frontier rows1408) : Frontier rows1440 := by
  refine extend ?_ links1440
  unfold ext1440
  refine put (fetch h0288 13 rfl) ?_
  refine put (fetch h0704 18 rfl) ?_
  refine put (fetch h1088 6 rfl) ?_
  refine put (fetch h1120 21 rfl) ?_
  refine put (fetch h1408 1 rfl) ?_
  refine put (fetch h1408 2 rfl) ?_
  refine put (fetch h1408 3 rfl) ?_
  refine put (fetch h1408 4 rfl) ?_
  refine put (fetch h1408 5 rfl) ?_
  refine put (fetch h1408 6 rfl) ?_
  refine put (fetch h1408 7 rfl) ?_
  refine put (fetch h1408 8 rfl) ?_
  refine put (fetch h1408 9 rfl) ?_
  refine put (fetch h1408 10 rfl) ?_
  refine put (fetch h1408 11 rfl) ?_
  refine put (fetch h1408 12 rfl) ?_
  refine put (fetch h1408 13 rfl) ?_
  refine put (fetch h1408 14 rfl) ?_
  refine put (fetch h1408 15 rfl) ?_
  refine put (fetch h1408 16 rfl) ?_
  refine put (fetch h1408 17 rfl) ?_
  refine put (fetch h1408 18 rfl) ?_
  refine put (fetch h1408 19 rfl) ?_
  refine put (fetch h1408 20 rfl) ?_
  refine put (fetch h1408 21 rfl) ?_
  refine put (fetch h1408 22 rfl) ?_
  refine put (fetch h1408 23 rfl) ?_
  refine put (fetch h1408 24 rfl) ?_
  refine put (fetch h1408 25 rfl) ?_
  refine put (fetch h1408 26 rfl) ?_
  refine put (fetch h1408 27 rfl) ?_
  refine put (fetch h1408 28 rfl) ?_
  refine put (fetch h1408 29 rfl) ?_
  refine put (fetch h1408 30 rfl) ?_
  refine put (fetch h1408 31 rfl) ?_
  exact noItems

end Eight.Table
