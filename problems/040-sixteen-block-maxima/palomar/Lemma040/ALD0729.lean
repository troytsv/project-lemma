module

public import Lemma040.Route

@[expose] public section

namespace Heavy.AllLow.R_729
set_option maxHeartbeats 6000000
set_option maxRecDepth 16384
noncomputable def base : List Nat := [9856,18176,33216,39936,59392,61440]

noncomputable def page0 : List Op := [
  .pay ⟨206,[0,0,0,0,0,0,27,36,36,45,49,40,40,76,76,107],54,152,[]⟩
]
noncomputable def out0 : List Frame := []
theorem check0 : run base page0 [initial] = some out0 := by decide +kernel

noncomputable def pages : List (List Op) := [page0]
theorem certified : Certified base pages :=
  ⟨by decide +kernel, .more check0 (.nil)⟩
end Heavy.AllLow.R_729
namespace Heavy.AllLow.R_730
set_option maxHeartbeats 6000000
set_option maxRecDepth 16384
noncomputable def base : List Nat := [9856,18176,33376,39936,59392,61440]

noncomputable def page0 : List Op := [
  .pay ⟨74,[0,0,0,0,0,9,9,9,9,18,28,19,19,19,19,38],18,56,[]⟩
]
noncomputable def out0 : List Frame := []
theorem check0 : run base page0 [initial] = some out0 := by decide +kernel

noncomputable def pages : List (List Op) := [page0]
theorem certified : Certified base pages :=
  ⟨by decide +kernel, .more check0 (.nil)⟩
end Heavy.AllLow.R_730
namespace Heavy.AllLow.R_731
set_option maxHeartbeats 6000000
set_option maxRecDepth 16384
noncomputable def base : List Nat := [9856,21760,33216,36352,59392,61440]

noncomputable def page0 : List Op := [
  .pay ⟨412,[0,0,0,0,0,0,82,82,85,156,159,156,84,81,84,163],90,322,[]⟩
]
noncomputable def out0 : List Frame := []
theorem check0 : run base page0 [initial] = some out0 := by decide +kernel

noncomputable def pages : List (List Op) := [page0]
theorem certified : Certified base pages :=
  ⟨by decide +kernel, .more check0 (.nil)⟩
end Heavy.AllLow.R_731
namespace Heavy.AllLow.R_732
set_option maxHeartbeats 6000000
set_option maxRecDepth 16384
noncomputable def base : List Nat := [9856,35008,41008,49920,52224,61440]

noncomputable def page0 : List Op := [
  .pay ⟨289,[0,0,0,0,26,26,7,71,57,64,64,64,57,90,114,147],78,211,[]⟩
]
noncomputable def out0 : List Frame := []
theorem check0 : run base page0 [initial] = some out0 := by decide +kernel

noncomputable def pages : List (List Op) := [page0]
theorem certified : Certified base pages :=
  ⟨by decide +kernel, .more check0 (.nil)⟩
end Heavy.AllLow.R_732
namespace Heavy.AllLow.R_733
set_option maxHeartbeats 6000000
set_option maxRecDepth 16384
noncomputable def base : List Nat := [9984,10288,36352,41152,51456,61440]

noncomputable def page0 : List Op := [
  .pay ⟨62,[0,0,0,0,7,7,7,7,17,17,17,24,0,24,17,24],14,48,[]⟩
]
noncomputable def out0 : List Frame := []
theorem check0 : run base page0 [initial] = some out0 := by decide +kernel

noncomputable def pages : List (List Op) := [page0]
theorem certified : Certified base pages :=
  ⟨by decide +kernel, .more check0 (.nil)⟩
end Heavy.AllLow.R_733
namespace Heavy.AllLow.R_734
set_option maxHeartbeats 6000000
set_option maxRecDepth 16384
noncomputable def base : List Nat := [9984,10336,36352,45184,51456,61440]

noncomputable def page0 : List Op := [
  .pay ⟨60,[0,0,0,0,0,7,7,7,16,16,16,23,7,23,16,23],14,46,[]⟩
]
noncomputable def out0 : List Frame := []
theorem check0 : run base page0 [initial] = some out0 := by decide +kernel

noncomputable def pages : List (List Op) := [page0]
theorem certified : Certified base pages :=
  ⟨by decide +kernel, .more check0 (.nil)⟩
end Heavy.AllLow.R_734
namespace Heavy.AllLow.R_735
set_option maxHeartbeats 6000000
set_option maxRecDepth 16384
noncomputable def base : List Nat := [9984,10336,41344,51712,52224,61440]

noncomputable def page0 : List Op := [
  .pay ⟨147,[0,0,0,0,0,19,19,1,36,35,35,54,19,55,54,55],38,109,[]⟩
]
noncomputable def out0 : List Frame := []
theorem check0 : run base page0 [initial] = some out0 := by decide +kernel

noncomputable def pages : List (List Op) := [page0]
theorem certified : Certified base pages :=
  ⟨by decide +kernel, .more check0 (.nil)⟩
end Heavy.AllLow.R_735
namespace Heavy.AllLow.R_736
set_option maxHeartbeats 6000000
set_option maxRecDepth 16384
noncomputable def base : List Nat := [9984,10432,21632,36352,51456,61440]

noncomputable def page0 : List Op := [
  .pay ⟨26,[0,0,0,0,0,0,5,5,7,7,7,9,5,7,9,9],5,21,[]⟩
]
noncomputable def out0 : List Frame := []
theorem check0 : run base page0 [initial] = some out0 := by decide +kernel

noncomputable def pages : List (List Op) := [page0]
theorem certified : Certified base pages :=
  ⟨by decide +kernel, .more check0 (.nil)⟩
end Heavy.AllLow.R_736
namespace Heavy.AllLow.R_737
set_option maxHeartbeats 6000000
set_option maxRecDepth 16384
noncomputable def base : List Nat := [9984,14464,17600,36352,51456,61440]

noncomputable def page0 : List Op := [
  .pay ⟨11,[0,0,0,0,0,0,2,3,3,3,3,3,3,4,3,3],2,9,[]⟩
]
noncomputable def out0 : List Frame := []
theorem check0 : run base page0 [initial] = some out0 := by decide +kernel

noncomputable def pages : List (List Op) := [page0]
theorem certified : Certified base pages :=
  ⟨by decide +kernel, .more check0 (.nil)⟩
end Heavy.AllLow.R_737
namespace Heavy.AllLow.R_738
set_option maxHeartbeats 6000000
set_option maxRecDepth 16384
noncomputable def base : List Nat := [9984,14592,33216,51712,52224,61440]

noncomputable def page0 : List Op := [
  .pay ⟨48,[0,0,0,0,0,0,4,4,25,11,11,11,10,21,11,15],12,36,[]⟩
]
noncomputable def out0 : List Frame := []
theorem check0 : run base page0 [initial] = some out0 := by decide +kernel

noncomputable def pages : List (List Op) := [page0]
theorem certified : Certified base pages :=
  ⟨by decide +kernel, .more check0 (.nil)⟩
end Heavy.AllLow.R_738
namespace Heavy.AllLow.R_739
set_option maxHeartbeats 6000000
set_option maxRecDepth 16384
noncomputable def base : List Nat := [9984,14848,20800,35200,52224,61440]

noncomputable def page0 : List Op := [
  .pay ⟨18,[0,0,0,0,0,0,5,5,5,5,5,5,5,5,5,5],3,15,[]⟩
]
noncomputable def out0 : List Frame := []
theorem check0 : run base page0 [initial] = some out0 := by decide +kernel

noncomputable def pages : List (List Op) := [page0]
theorem certified : Certified base pages :=
  ⟨by decide +kernel, .more check0 (.nil)⟩
end Heavy.AllLow.R_739
namespace Heavy.AllLow.R_740
set_option maxHeartbeats 6000000
set_option maxRecDepth 16384
noncomputable def base : List Nat := [9984,14848,24768,35200,52224,61440]

noncomputable def page0 : List Op := [
  .pay ⟨166,[0,0,0,0,0,0,14,35,21,55,34,55,55,69,48,55],42,124,[]⟩
]
noncomputable def out0 : List Frame := []
theorem check0 : run base page0 [initial] = some out0 := by decide +kernel

noncomputable def pages : List (List Op) := [page0]
theorem certified : Certified base pages :=
  ⟨by decide +kernel, .more check0 (.nil)⟩
end Heavy.AllLow.R_740
namespace Heavy.AllLow.R_741
set_option maxHeartbeats 6000000
set_option maxRecDepth 16384
noncomputable def base : List Nat := [9984,14848,35200,41056,52224,61440]

noncomputable def page0 : List Op := [
  .pay ⟨166,[0,0,0,0,0,14,14,21,21,55,34,55,55,69,34,69],42,124,[]⟩
]
noncomputable def out0 : List Frame := []
theorem check0 : run base page0 [initial] = some out0 := by decide +kernel

noncomputable def pages : List (List Op) := [page0]
theorem certified : Certified base pages :=
  ⟨by decide +kernel, .more check0 (.nil)⟩
end Heavy.AllLow.R_741
namespace Heavy.AllLow.R_742
set_option maxHeartbeats 6000000
set_option maxRecDepth 16384
noncomputable def base : List Nat := [9984,16736,41344,51712,52224,61440]

noncomputable def page0 : List Op := [
  .pay ⟨86,[0,0,0,0,0,8,8,0,35,27,27,27,0,27,35,27],24,62,[]⟩
]
noncomputable def out0 : List Frame := []
theorem check0 : run base page0 [initial] = some out0 := by decide +kernel

noncomputable def pages : List (List Op) := [page0]
theorem certified : Certified base pages :=
  ⟨by decide +kernel, .more check0 (.nil)⟩
end Heavy.AllLow.R_742
namespace Heavy.AllLow.R_743
set_option maxHeartbeats 6000000
set_option maxRecDepth 16384
noncomputable def base : List Nat := [9984,16992,21632,36352,51456,61440]

noncomputable def page0 : List Op := [
  .pay ⟨62,[0,0,0,0,0,7,7,7,17,24,24,17,7,17,24,17],14,48,[]⟩
]
noncomputable def out0 : List Frame := []
theorem check0 : run base page0 [initial] = some out0 := by decide +kernel

noncomputable def pages : List (List Op) := [page0]
theorem certified : Certified base pages :=
  ⟨by decide +kernel, .more check0 (.nil)⟩
end Heavy.AllLow.R_743
namespace Heavy.AllLow.R_744
set_option maxHeartbeats 6000000
set_option maxRecDepth 16384
noncomputable def base : List Nat := [9984,17568,36352,41152,51456,61440]

noncomputable def page0 : List Op := [
  .pay ⟨126,[0,0,0,0,0,16,16,23,32,41,48,41,0,39,39,48],30,96,[]⟩
]
noncomputable def out0 : List Frame := []
theorem check0 : run base page0 [initial] = some out0 := by decide +kernel

noncomputable def pages : List (List Op) := [page0]
theorem certified : Certified base pages :=
  ⟨by decide +kernel, .more check0 (.nil)⟩
end Heavy.AllLow.R_744
namespace Heavy.AllLow.R_745
set_option maxHeartbeats 6000000
set_option maxRecDepth 16384
noncomputable def base : List Nat := [9984,17600,36352,45184,51456,61440]

noncomputable def page0 : List Op := [
  .pay ⟨8,[0,0,0,0,0,0,1,1,2,2,3,2,1,3,3,3],2,6,[]⟩
]
noncomputable def out0 : List Frame := []
theorem check0 : run base page0 [initial] = some out0 := by decide +kernel

noncomputable def pages : List (List Op) := [page0]
theorem certified : Certified base pages :=
  ⟨by decide +kernel, .more check0 (.nil)⟩
end Heavy.AllLow.R_745
namespace Heavy.AllLow.R_746
set_option maxHeartbeats 6000000
set_option maxRecDepth 16384
noncomputable def base : List Nat := [9984,18176,33472,39936,59392,61440]

noncomputable def page0 : List Op := [
  .pay ⟨125,[0,0,0,0,0,0,11,11,27,38,54,27,27,27,27,65],33,92,[]⟩
]
noncomputable def out0 : List Frame := []
theorem check0 : run base page0 [initial] = some out0 := by decide +kernel

noncomputable def pages : List (List Op) := [page0]
theorem certified : Certified base pages :=
  ⟨by decide +kernel, .more check0 (.nil)⟩
end Heavy.AllLow.R_746
namespace Heavy.AllLow.R_747
set_option maxHeartbeats 6000000
set_option maxRecDepth 16384
noncomputable def base : List Nat := [9984,21632,35200,36352,49472,61440]

noncomputable def page0 : List Op := [
  .pay ⟨44,[0,0,0,0,0,0,0,11,11,12,12,12,11,11,11,22],10,34,[]⟩
]
noncomputable def out0 : List Frame := []
theorem check0 : run base page0 [initial] = some out0 := by decide +kernel

noncomputable def pages : List (List Op) := [page0]
theorem certified : Certified base pages :=
  ⟨by decide +kernel, .more check0 (.nil)⟩
end Heavy.AllLow.R_747
namespace Heavy.AllLow.R_748
set_option maxHeartbeats 6000000
set_option maxRecDepth 16384
noncomputable def base : List Nat := [9984,26656,35200,36352,49472,61440]

noncomputable def page0 : List Op := [
  .pay ⟨94,[0,0,0,0,0,16,2,19,21,19,19,35,16,35,34,37],22,72,[]⟩
]
noncomputable def out0 : List Frame := []
theorem check0 : run base page0 [initial] = some out0 := by decide +kernel

noncomputable def pages : List (List Op) := [page0]
theorem certified : Certified base pages :=
  ⟨by decide +kernel, .more check0 (.nil)⟩
end Heavy.AllLow.R_748
namespace Heavy.AllLow.R_749
set_option maxHeartbeats 6000000
set_option maxRecDepth 16384
noncomputable def base : List Nat := [9984,35200,36352,41008,49472,61440]

noncomputable def page0 : List Op := [
  .pay ⟨42,[0,0,0,0,4,4,4,9,13,13,13,13,2,15,6,19],10,32,[]⟩
]
noncomputable def out0 : List Frame := []
theorem check0 : run base page0 [initial] = some out0 := by decide +kernel

noncomputable def pages : List (List Op) := [page0]
theorem certified : Certified base pages :=
  ⟨by decide +kernel, .more check0 (.nil)⟩
end Heavy.AllLow.R_749
namespace Heavy.AllLow.R_750
set_option maxHeartbeats 6000000
set_option maxRecDepth 16384
noncomputable def base : List Nat := [10264,10336,35456,41728,52224,61440]

noncomputable def page0 : List Op := [
  .enter 32844,
  .enter 6464,
  .pay ⟨72,[0,0,3,11,8,11,18,4,15,15,4,23,15,30,15,30],16,56,[34819]⟩,
  .image [0,1,2,3,4,5,6,8,7,9,12,13,10,11,14,15] [6464],
  .image [0,1,2,6,5,4,3,7,8,9,10,11,12,13,14,15] [6464,9408],
  .bundle [16936,16968,16976] 16936 ⟨8,[0,0,0,1,1,1,1,1,1,2,1,3,1,3,2,4],2,6,[]⟩,
  .enter 32818,
  .pay ⟨210,[0,40,40,43,43,43,43,28,28,56,28,62,28,62,56,84],12,170,[]⟩,
  .image [1,0,2,3,4,5,6,7,8,9,10,11,12,13,14,15] [32818],
  .enter 32810,
  .pay ⟨472,[0,65,65,130,65,71,71,47,47,94,47,165,47,165,94,206],83,389,[32849]⟩,
  .image [1,0,2,3,4,5,6,7,8,9,10,11,12,13,14,15] [32810],
  .image [0,1,2,6,5,4,3,7,8,9,10,11,12,13,14,15] [32809,32810],
  .enter 6404,
  .pay ⟨11,[0,0,2,2,2,2,2,2,2,2,2,4,2,4,2,4],1,10,[34819]⟩,
  .image [0,1,2,3,4,5,6,8,7,9,12,13,10,11,14,15] [6404],
  .enter 32841,
  .pay ⟨9,[1,0,1,2,1,1,2,1,1,2,1,3,1,3,2,4],2,7,[]⟩,
  .image [1,0,2,3,4,5,6,7,8,9,10,11,12,13,14,15] [32841],
  .pay ⟨70,[0,0,8,9,9,9,9,8,8,16,8,26,8,26,16,32],20,58,[]⟩,
  .image [0,1,2,4,3,5,6,7,8,9,10,11,12,13,14,15] [32844],
  .image [0,1,2,3,4,6,5,7,8,9,10,11,12,13,14,15] [32844,32852],
  .image [0,2,1,3,4,5,6,7,8,9,10,11,12,13,14,15] [32812,32820,32844,32852],
  .image [1,0,2,3,4,5,6,7,8,9,10,11,12,13,14,15] [32810,32818,32842,32850],
  .enter 6408,
  .pay ⟨183,[0,0,0,39,28,22,22,11,39,39,11,61,39,78,39,78],44,139,[]⟩,
  .image [0,1,2,4,3,5,6,7,8,9,10,11,12,13,14,15] [6408],
  .image [0,1,2,3,4,5,6,8,7,9,12,13,10,11,14,15] [6408,6416],
  .image [0,1,2,5,6,3,4,7,8,9,10,11,12,13,14,15] [6408,6416,9352,9360],
  .enter 6401,
  .pay ⟨67,[13,0,0,9,9,9,9,13,13,13,13,31,13,18,13,26],10,57,[10246]⟩,
  .image [1,0,2,3,4,5,6,7,8,9,10,11,12,13,14,15] [6401],
  .image [0,1,2,3,4,5,6,8,7,9,12,13,10,11,14,15] [6401,6402],
  .image [0,2,1,3,4,5,6,7,8,9,10,11,12,13,14,15] [6402,9346],
  .bundle [32872,32824,32856,32880] 32872 ⟨74,[0,0,0,15,15,15,15,2,12,14,12,29,2,29,14,29],16,58,[]⟩,
  .bundle [16936,16944,16968,16976] 16936 ⟨8,[0,0,0,1,1,1,1,1,1,2,1,3,1,3,2,4],2,6,[]⟩,
  .pay ⟨34,[0,0,0,3,3,3,3,4,4,8,4,14,4,14,8,16],12,26,[]⟩
]
noncomputable def out0 : List Frame := []
theorem check0 : run base page0 [initial] = some out0 := by decide +kernel

noncomputable def pages : List (List Op) := [page0]
theorem certified : Certified base pages :=
  ⟨by decide +kernel, .more check0 (.nil)⟩
end Heavy.AllLow.R_750
namespace Heavy.AllLow.R_751
set_option maxHeartbeats 6000000
set_option maxRecDepth 16384
noncomputable def base : List Nat := [10264,18816,24672,43520,52224,61440]

noncomputable def page0 : List Op := [
  .pay ⟨37,[6,6,6,6,6,6,6,6,6,6,6,12,7,13,13,13],0,31,[]⟩
]
noncomputable def out0 : List Frame := []
theorem check0 : run base page0 [initial] = some out0 := by decide +kernel

noncomputable def pages : List (List Op) := [page0]
theorem certified : Certified base pages :=
  ⟨by decide +kernel, .more check0 (.nil)⟩
end Heavy.AllLow.R_751
namespace Heavy.AllLow.R_752
set_option maxHeartbeats 6000000
set_option maxRecDepth 16384
noncomputable def base : List Nat := [10264,25216,35584,41056,52224,61440]

noncomputable def page0 : List Op := [
  .bundle [16944,16936,16976,16968] 16944 ⟨196,[0,0,0,33,33,33,33,63,30,63,30,63,1,67,64,64],36,160,[]⟩,
  .enter 16680,
  .enter 16720,
  .pay ⟨29,[0,0,0,5,5,5,5,5,5,5,10,10,0,10,10,10],4,25,[]⟩,
  .enter 6304,
  .pay ⟨146,[0,0,0,33,15,28,10,22,18,22,29,51,22,47,55,61],30,116,[]⟩,
  .enter 18498,
  .pay ⟨433,[0,57,0,88,31,57,57,57,81,81,21,133,93,181,171,138],93,340,[]⟩,
  .image [1,0,2,3,4,5,6,7,8,9,10,11,12,13,14,15] [18498],
  .image [0,2,1,3,4,5,6,7,8,9,10,11,12,13,14,15] [18498],
  .enter 9476,
  .pay ⟨192,[0,0,28,44,25,31,12,12,47,31,28,44,39,79,70,70],38,154,[]⟩,
  .image [0,2,1,3,4,5,6,7,8,9,10,11,12,13,14,15] [9476],
  .image [1,0,2,3,4,5,6,7,8,9,10,11,12,13,14,15] [9474],
  .enter 32908,
  .pay ⟨511,[0,0,81,130,49,81,33,87,87,87,54,136,114,196,168,201],93,418,[]⟩,
  .image [0,2,1,3,4,5,6,7,8,9,10,11,12,13,14,15] [32908],
  .image [1,0,2,3,4,5,6,7,8,9,10,11,12,13,14,15] [32906],
  .pay ⟨400,[0,0,0,61,49,24,12,45,57,57,45,106,111,184,168,180],114,298,[]⟩,
  .image [0,1,2,4,3,5,6,7,8,9,10,11,12,13,14,15] [16680],
  .image [0,1,2,3,4,6,5,7,8,9,10,11,12,13,14,15] [16680,16688],
  .enter 9732,
  .pay ⟨75,[0,0,13,9,9,7,7,13,13,26,13,22,6,35,19,26],14,61,[10243]⟩,
  .image [0,2,1,3,4,5,6,7,8,9,10,11,12,13,14,15] [9732],
  .image [1,0,2,3,4,5,6,7,8,9,10,11,12,13,14,15] [9730],
  .enter 6304,
  .pay ⟨750,[0,0,0,105,105,52,2,53,71,71,103,226,259,314,312,382],210,540,[]⟩,
  .image [0,1,2,3,4,6,5,7,8,9,10,11,12,13,14,15] [6304],
  .enter 9476,
  .pay ⟨330,[0,0,30,47,47,13,13,30,57,57,30,74,102,162,132,142],81,249,[10243]⟩,
  .image [0,2,1,3,4,5,6,7,8,9,10,11,12,13,14,15] [9476],
  .image [1,0,2,3,4,5,6,7,8,9,10,11,12,13,14,15] [9474],
  .enter 32914,
  .pay ⟨155,[0,21,0,14,35,3,3,21,21,21,0,35,54,71,54,78],42,113,[]⟩,
  .image [0,1,2,4,3,5,6,7,8,9,10,11,12,13,14,15] [32914],
  .image [1,0,2,3,4,5,6,7,8,9,10,11,12,13,14,15] [32906,32914],
  .image [0,2,1,3,4,5,6,7,8,9,10,11,12,13,14,15] [32906,32914],
  .pay ⟨424,[0,0,0,55,55,12,12,39,51,51,51,118,129,196,180,204],126,310,[]⟩
]
noncomputable def out0 : List Frame := []
theorem check0 : run base page0 [initial] = some out0 := by decide +kernel

noncomputable def pages : List (List Op) := [page0]
theorem certified : Certified base pages :=
  ⟨by decide +kernel, .more check0 (.nil)⟩
end Heavy.AllLow.R_752
namespace Heavy.AllLow.R_753
set_option maxHeartbeats 6000000
set_option maxRecDepth 16384
noncomputable def base : List Nat := [10288,13824,35584,41152,52224,61440]

noncomputable def page0 : List Op := [
  .pay ⟨81,[0,0,0,0,7,7,7,7,0,23,23,30,23,37,23,30],21,60,[]⟩
]
noncomputable def out0 : List Frame := []
theorem check0 : run base page0 [initial] = some out0 := by decide +kernel

noncomputable def pages : List (List Op) := [page0]
theorem certified : Certified base pages :=
  ⟨by decide +kernel, .more check0 (.nil)⟩
end Heavy.AllLow.R_753
namespace Heavy.AllLow.R_754
set_option maxHeartbeats 6000000
set_option maxRecDepth 16384
noncomputable def base : List Nat := [10288,15360,35584,41152,52224,61440]

noncomputable def page0 : List Op := [
  .pay ⟨2,[0,0,0,0,0,0,0,0,0,0,1,1,1,1,1,1],0,2,[]⟩
]
noncomputable def out0 : List Frame := []
theorem check0 : run base page0 [initial] = some out0 := by decide +kernel

noncomputable def pages : List (List Op) := [page0]
theorem certified : Certified base pages :=
  ⟨by decide +kernel, .more check0 (.nil)⟩
end Heavy.AllLow.R_754
namespace Heavy.AllLow.R_755
set_option maxHeartbeats 6000000
set_option maxRecDepth 16384
noncomputable def base : List Nat := [10288,16936,24768,41728,52224,61440]

noncomputable def page0 : List Op := [
  .enter 9288,
  .pay ⟨172,[0,0,0,33,22,40,33,18,15,33,33,40,30,70,66,63],36,136,[]⟩,
  .image [0,1,2,3,4,5,7,6,8,9,10,11,12,13,14,15] [9288],
  .image [0,1,2,4,3,5,6,7,10,11,8,9,12,14,13,15] [9288,9352],
  .enter 9228,
  .pay ⟨146,[0,0,24,32,24,32,15,15,24,32,24,24,27,66,50,51],24,122,[24579]⟩,
  .image [0,2,1,3,4,5,6,7,8,9,10,11,12,13,14,15] [9228],
  .image [0,1,2,4,3,5,6,7,10,11,8,9,12,14,13,15] [9226,9228],
  .image [1,0,2,3,4,5,6,7,8,9,10,11,12,13,14,15] [9226,16658],
  .bundle [34952,10880,10816,10376,34976,10312,11272,34912,9376,9312,35456,33440,35392,9736,9856,33376,9792,32936,34888,32872,32992,33952,33888] 34952 ⟨155,[0,0,0,21,14,35,21,21,3,24,21,35,33,71,75,57],42,113,[]⟩,
  .image [0,1,2,4,3,5,6,7,10,11,8,9,12,14,13,15] [9312,9376,9736,9792,9856,10312,10376,10816,10880,11272,32872,32936,33888,33952,34888,34952],
  .bundle [9480,9240,16664,17680] 9480 ⟨98,[0,0,0,20,20,20,9,9,20,20,20,20,11,40,40,31],18,80,[]⟩,
  .enter 6784,
  .pay ⟨120,[0,0,0,14,14,28,3,17,14,28,14,28,33,50,50,47],28,92,[]⟩,
  .image [0,1,2,3,4,5,7,6,8,9,10,11,12,13,14,15] [6784],
  .enter 32920,
  .enter 32932,
  .pay ⟨17,[1,1,4,3,3,5,1,4,1,3,1,3,4,6,6,7],2,14,[]⟩,
  .image [0,2,1,3,4,5,6,7,8,9,10,11,12,13,14,15] [32932],
  .image [1,0,2,3,4,5,6,7,8,9,10,11,12,13,14,15] [32930],
  .enter 32866,
  .pay ⟨33,[0,6,0,6,6,10,6,4,3,5,3,5,7,12,12,13],6,29,[]⟩,
  .image [1,0,2,3,4,5,6,7,8,9,10,11,12,13,14,15] [32866],
  .image [0,2,1,3,4,5,6,7,8,9,10,11,12,13,14,15] [32866],
  .bundle [18696,10504] 18696 ⟨272,[0,0,0,64,41,46,1,42,59,59,13,59,43,126,103,97],69,203,[]⟩,
  .image [0,1,2,4,3,5,6,7,10,11,8,9,12,14,13,15] [10504,18696],
  .enter 16916,
  .pay ⟨20,[2,2,3,3,4,4,2,2,2,5,2,4,5,8,8,7],2,17,[32856]⟩,
  .image [0,2,1,3,4,5,6,7,8,9,10,11,12,13,14,15] [16916],
  .image [0,1,2,4,3,5,6,7,10,11,8,9,12,14,13,15] [16914,16916],
  .image [1,0,2,3,4,5,6,7,8,9,10,11,12,13,14,15] [10250,16914],
  .pay ⟨25,[0,0,0,3,3,6,0,0,0,3,0,3,10,13,13,10],9,22,[32856]⟩,
  .image [0,1,2,3,4,5,7,6,8,9,10,11,12,13,14,15] [32920],
  .enter 32868,
  .enter 32930,
  .pay ⟨57,[0,7,7,7,8,19,7,7,2,9,3,8,15,22,22,24],11,44,[16673]⟩,
  .image [1,0,2,3,4,5,6,7,8,9,10,11,12,13,14,15] [32930],
  .bundle [9504,17696] 9504 ⟨59,[0,0,7,7,7,21,9,2,7,7,7,7,15,24,24,22],14,45,[]⟩,
  .enter 9250,
  .pay ⟨411,[0,51,36,58,51,124,53,17,36,73,51,51,102,185,156,153],81,330,[16673]⟩,
  .image [1,0,2,3,4,5,6,7,8,9,10,11,12,13,14,15] [9250],
  .image [0,1,2,4,3,5,6,7,10,11,8,9,12,14,13,15] [9249,9250],
  .enter 18692,
  .pay ⟨347,[0,0,57,59,33,92,57,21,57,59,36,90,78,132,137,114],63,284,[]⟩,
  .image [0,1,2,4,3,5,6,7,10,11,8,9,12,14,13,15] [18692],
  .enter 32932,
  .pay ⟨75,[0,0,14,10,10,24,14,14,8,13,8,13,6,28,28,26],15,64,[]⟩,
  .enter 32865,
  .enter 9252,
  .pay ⟨487,[36,0,72,48,72,156,108,72,53,101,77,77,57,182,182,151],72,381,[]⟩,
  .image [0,1,2,4,3,5,6,7,10,11,8,9,12,14,13,15] [9252],
  .enter 32866,
  .pay ⟨765,[80,80,80,143,143,223,160,109,105,151,105,151,194,248,248,261],29,702,[]⟩,
  .pay ⟨25,[0,0,0,3,3,6,0,0,0,3,0,3,10,13,13,10],9,22,[]⟩,
  .image [1,0,2,3,4,5,6,7,8,9,10,11,12,13,14,15] [32865],
  .pay ⟨56,[0,0,3,7,7,14,3,3,0,7,0,7,21,28,28,21],18,45,[]⟩,
  .image [0,1,2,3,4,5,7,6,8,9,10,11,12,13,14,15] [32868],
  .image [0,2,1,3,4,5,6,7,8,9,10,11,12,13,14,15] [32868,32932],
  .image [1,0,2,3,4,5,6,7,8,9,10,11,12,13,14,15] [32866,32930],
  .enter 18692,
  .pay ⟨155,[0,0,21,21,14,35,3,3,21,21,0,35,54,71,78,54],42,113,[]⟩,
  .image [0,2,1,3,4,5,6,7,8,9,10,11,12,13,14,15] [18692],
  .image [0,1,2,4,3,5,6,7,10,11,8,9,12,14,13,15] [18690,18692],
  .image [1,0,2,3,4,5,6,7,8,9,10,11,12,13,14,15] [9730,18690],
  .bundle [9984,19712] 9984 ⟨156,[0,0,0,15,15,30,10,10,28,43,28,43,15,68,68,43],45,126,[]⟩
]
noncomputable def out0 : List Frame := [⟨[],[],[9729,18689,9730,9732,18690,18692,32865,32929,32866,32930,32932,32868,32856,32920,6720,6784,9480,9240,16664,17680,16736,16800,18704,18752,18816,16976,17040,19008,19072,17168,32880,32944,33120,33184,33360,33424,34952,10880,10816,10376,34976,10312,11272,34912,9376,9312,35456,33440,35392,9736,9856,33376,9792,32936,34888,32872,32992,33952,33888,9225,16657,16658,16660,9226,9228,16720,16784,9352,9288],[9984,19712]⟩]
theorem check0 : run base page0 [initial] = some out0 := by decide +kernel

noncomputable def page1 : List Op := [
  .pay ⟨25,[0,0,0,3,3,6,0,0,0,3,0,3,10,13,13,10],9,19,[]⟩
]
noncomputable def out1 : List Frame := []
theorem check1 : run base page1 out0 = some out1 := by decide +kernel

noncomputable def pages : List (List Op) := [page0,page1]
theorem certified : Certified base pages :=
  ⟨by decide +kernel, .more check0 (.more check1 (.nil))⟩
end Heavy.AllLow.R_755
namespace Heavy.AllLow.R_756
set_option maxHeartbeats 6000000
set_option maxRecDepth 16384
noncomputable def base : List Nat := [10288,17056,35584,41152,52224,61440]

noncomputable def page0 : List Op := [
  .bundle [6336,22592] 6336 ⟨22,[0,0,0,0,3,4,6,7,3,4,0,6,6,9,7,9],3,19,[]⟩,
  .image [0,1,2,3,4,5,8,9,6,7,12,13,10,11,14,15] [6336],
  .enter 9736,
  .pay ⟨394,[0,0,0,64,55,92,36,73,37,101,64,92,91,155,128,164],74,320,[]⟩,
  .image [0,1,3,2,4,5,6,7,8,9,10,11,12,13,14,15] [9736],
  .image [0,1,2,3,4,5,8,9,6,7,12,13,10,11,14,15] [9732,9736],
  .image [0,2,1,3,4,5,6,7,8,9,10,11,12,13,14,15] [6276,9732],
  .image [1,0,2,3,4,5,6,7,8,9,10,11,12,13,14,15] [6274,9730],
  .enter 16720,
  .pay ⟨69,[0,0,0,0,16,16,16,16,16,16,5,21,5,21,21,26],11,58,[]⟩,
  .enter 33304,
  .enter 32806,
  .pay ⟨176,[8,33,33,25,32,41,27,34,25,50,25,51,25,52,51,69],8,143,[]⟩,
  .image [1,0,2,3,4,5,6,7,8,9,10,11,12,13,14,15] [32806],
  .image [0,2,1,3,4,5,6,7,8,9,10,11,12,13,14,15] [32805],
  .enter 32809,
  .pay ⟨318,[52,7,7,52,48,78,34,64,34,82,34,105,34,87,94,136],56,255,[]⟩,
  .image [1,0,2,3,4,5,6,7,8,9,10,11,12,13,14,15] [32809],
  .image [0,2,1,3,4,5,6,7,8,9,10,11,12,13,14,15] [32810],
  .enter 33057,
  .pay ⟨713,[144,0,0,60,156,200,75,131,144,176,75,171,75,186,206,321],132,596,[]⟩,
  .image [1,0,2,3,4,5,6,7,8,9,10,11,12,13,14,15] [33057],
  .image [0,2,1,3,4,5,6,7,8,9,10,11,12,13,14,15] [33058],
  .enter 32865,
  .pay ⟨1542,[259,52,52,169,298,375,259,246,169,402,169,454,169,415,519,649],245,1245,[]⟩,
  .image [1,0,2,3,4,5,6,7,8,9,10,11,12,13,14,15] [32865],
  .image [0,2,1,3,4,5,6,7,8,9,10,11,12,13,14,15] [32866],
  .enter 33120,
  .pay ⟨47,[0,0,0,0,8,17,16,9,16,9,3,11,3,11,12,22],8,39,[]⟩,
  .enter 9792,
  .pay ⟨608,[0,0,0,21,108,131,129,131,66,152,129,153,63,216,194,237],111,497,[]⟩,
  .bundle [32872,18504] 18504 ⟨21,[0,0,0,5,5,5,5,5,0,5,0,5,1,6,6,11],5,16,[]⟩,
  .enter 6720,
  .pay ⟨57,[0,0,0,0,9,9,16,13,3,18,4,16,16,23,17,20],12,45,[]⟩,
  .enter 33828,
  .pay ⟨342,[0,0,49,29,67,87,29,67,29,96,56,74,47,114,92,150],76,284,[]⟩,
  .image [0,2,1,3,4,5,6,7,8,9,10,11,12,13,14,15] [33828],
  .image [1,0,2,3,4,5,6,7,8,9,10,11,12,13,14,15] [33826],
  .enter 34080,
  .pay ⟨361,[0,0,0,0,45,103,42,61,84,97,84,123,3,90,100,168],90,274,[]⟩,
  .enter 33064,
  .pay ⟨765,[0,0,0,115,144,205,44,152,115,162,47,191,91,225,246,344],216,640,[9760]⟩,
  .enter 33832,
  .pay ⟨25,[0,0,0,6,6,6,0,6,0,6,6,6,1,7,7,13],6,20,[16992]⟩,
  .pay ⟨126,[13,13,13,13,26,26,13,26,15,28,20,35,26,39,46,48],13,113,[33888]⟩,
  .image [0,1,3,2,4,5,6,7,8,9,10,11,12,13,14,15] [33304],
  .image [0,1,2,3,4,5,8,9,6,7,12,13,10,11,14,15] [33300,33304],
  .image [0,2,1,3,4,5,6,7,8,9,10,11,12,13,14,15] [32916,33300],
  .image [1,0,2,3,4,5,6,7,8,9,10,11,12,13,14,15] [32914,33298],
  .enter 32806,
  .enter 32812,
  .enter 16736,
  .pay ⟨840,[0,67,134,67,117,285,151,151,151,151,102,219,102,219,253,338],83,690,[]⟩,
  .enter 49169,
  .pay ⟨140,[24,18,30,18,24,38,21,29,21,29,18,39,18,39,44,51],0,122,[]⟩,
  .bundle [32803,32809] 32803 ⟨390,[63,63,63,63,40,126,66,86,66,86,66,112,66,112,92,138],0,330,[]⟩,
  .pay ⟨1814,[0,173,346,173,200,546,242,392,242,392,242,534,242,534,484,749],300,1537,[32817]⟩,
  .image [0,2,1,3,4,5,6,7,8,9,10,11,12,13,14,15] [32812],
  .image [3,1,2,0,4,5,6,7,8,9,10,11,12,13,14,15] [32810,32812],
  .bundle [32872,32824,33064,49176] 32872 ⟨22,[0,3,3,3,3,7,3,4,3,4,3,6,3,6,7,9],3,19,[]⟩,
  .image [3,1,2,0,4,5,6,7,8,9,10,11,12,13,14,15] [32824,32872,33064,49176],
  .enter 32809,
  .pay ⟨258,[37,37,37,37,30,74,44,59,44,59,45,74,51,80,66,95],0,228,[]⟩
]
noncomputable def out0 : List Frame := [⟨[32806],[],[32817,32865,33057,49169,32872,32824,33064,49176,32803,32805,32810,32812,32913,33297,32914,33298,32916,32920,33300,33304,16720,6273,9729,6274,9730,6276,6280,9732,9736,9984,6336,22592],[32809]⟩,⟨[],[],[32913,33297,32914,33298,32916,32920,33300,33304,16720,6273,9729,6274,9730,6276,6280,9732,9736,9984,6336,22592],[32806]⟩]
theorem check0 : run base page0 [initial] = some out0 := by decide +kernel

noncomputable def page1 : List Op := [
  .enter 16736,
  .pay ⟨84,[0,11,11,0,11,27,12,15,12,15,12,23,12,23,27,35],11,73,[]⟩,
  .enter 6240,
  .pay ⟨421,[0,51,51,0,45,166,99,70,54,70,45,144,99,99,115,153],57,364,[]⟩,
  .image [0,1,2,3,4,5,8,9,6,7,12,13,10,11,14,15] [6240],
  .bundle [24836,24834] 24836 ⟨952,[0,147,147,0,87,265,63,178,153,184,96,252,198,348,325,363],177,787,[33168]⟩,
  .image [0,1,2,3,4,5,8,9,6,7,12,13,10,11,14,15] [24834,24836],
  .enter 36897,
  .pay ⟨919,[133,133,133,115,115,266,150,212,150,212,159,265,185,273,229,335],9,812,[]⟩,
  .image [3,1,2,0,4,5,6,7,8,9,10,11,12,13,14,15] [36897],
  .image [0,1,2,3,4,5,8,9,6,7,12,13,10,11,14,15] [36897,36904],
  .pay ⟨473,[0,54,54,0,67,128,68,115,68,115,54,149,54,149,115,190],101,426,[]⟩,
  .image [1,0,2,3,4,5,6,7,8,9,10,11,12,13,14,15] [32806],
  .image [0,1,3,2,4,5,6,7,8,9,10,11,12,13,14,15] [32805,32806],
  .image [0,2,1,3,4,5,6,7,8,9,10,11,12,13,14,15] [32805,32810],
  .enter 16784,
  .pay ⟨125,[0,0,0,0,30,30,16,30,30,30,5,51,21,37,35,42],23,102,[]⟩,
  .image [0,1,2,3,4,5,8,9,6,7,12,13,10,11,14,15] [16784],
  .enter 9792,
  .pay ⟨91,[0,0,0,0,15,19,18,19,9,22,18,24,12,33,31,36],18,73,[]⟩,
  .image [0,1,2,3,4,5,8,9,6,7,12,13,10,11,14,15] [9792],
  .enter 10760,
  .enter 9504,
  .pay ⟨11,[0,0,0,2,1,3,1,2,2,3,2,3,2,4,3,4],2,9,[]⟩,
  .enter 9600,
  .pay ⟨71,[0,0,0,15,9,11,3,20,12,20,12,24,15,27,20,21],12,59,[]⟩,
  .pay ⟨733,[0,0,0,105,78,139,39,139,33,172,105,255,144,261,283,294],195,577,[33064]⟩,
  .image [0,1,3,2,4,5,6,7,8,9,10,11,12,13,14,15] [10760],
  .image [0,1,2,3,4,5,8,9,6,7,12,13,10,11,14,15] [10756,10760],
  .image [0,2,1,3,4,5,6,7,8,9,10,11,12,13,14,15] [10372,10756],
  .image [1,0,2,3,4,5,6,7,8,9,10,11,12,13,14,15] [10370,10754],
  .enter 32866,
  .enter 9504,
  .pay ⟨109,[0,11,0,0,13,38,20,16,22,25,22,31,5,27,30,47],24,90,[]⟩,
  .pay ⟨186,[0,27,0,0,25,52,29,27,19,44,19,63,19,46,63,84],50,155,[]⟩,
  .image [1,0,2,3,4,5,6,7,8,9,10,11,12,13,14,15] [32866],
  .image [0,1,2,3,4,5,8,9,6,7,12,13,10,11,14,15] [32865,32866],
  .image [0,2,1,3,4,5,6,7,8,9,10,11,12,13,14,15] [32866,33058],
  .image [0,1,3,2,4,5,6,7,8,9,10,11,12,13,14,15] [32868,33060],
  .enter 6288,
  .pay ⟨491,[0,0,0,0,99,98,48,122,75,98,75,174,99,123,173,198],96,395,[]⟩,
  .image [0,1,2,3,4,5,8,9,6,7,12,13,10,11,14,15] [6288],
  .enter 16736,
  .pay ⟨196,[0,0,0,0,22,64,33,33,33,33,33,55,33,55,66,90],42,154,[]⟩,
  .enter 6720,
  .pay ⟨123,[0,0,0,0,19,19,34,29,7,38,8,34,34,51,37,44],26,97,[]⟩,
  .image [0,1,2,3,4,5,8,9,6,7,12,13,10,11,14,15] [6720],
  .bundle [6784,7296] 6784 ⟨496,[0,0,0,0,85,97,39,120,12,105,150,178,93,136,174,201],105,391,[]⟩,
  .image [0,1,2,3,4,5,8,9,6,7,12,13,10,11,14,15] [6784,7296],
  .enter 32976,
  .pay ⟨190,[0,0,0,0,45,61,45,61,12,28,12,69,12,57,40,81],48,154,[]⟩,
  .image [0,1,2,3,4,5,8,9,6,7,12,13,10,11,14,15] [32976],
  .enter 33314,
  .pay ⟨152,[0,32,0,0,14,46,25,32,7,39,21,35,18,57,39,71],35,124,[]⟩,
  .image [1,0,2,3,4,5,6,7,8,9,10,11,12,13,14,15] [33314],
  .image [0,1,2,3,4,5,8,9,6,7,12,13,10,11,14,15] [33313,33314],
  .image [0,2,1,3,4,5,6,7,8,9,10,11,12,13,14,15] [32930,33314],
  .image [0,1,3,2,4,5,6,7,8,9,10,11,12,13,14,15] [32932,33316],
  .enter 16992,
  .pay ⟨188,[0,0,0,0,20,59,54,54,15,54,15,35,0,74,54,84],45,143,[]⟩,
  .image [0,1,2,3,4,5,8,9,6,7,12,13,10,11,14,15] [16992],
  .enter 17040,
  .pay ⟨194,[0,0,0,0,55,55,12,67,12,67,8,75,8,75,71,40],44,150,[]⟩,
  .enter 33360,
  .pay ⟨156,[0,0,0,0,38,38,38,38,1,38,40,41,2,41,42,81],37,121,[6240]⟩
]
noncomputable def out1 : List Frame := [⟨[],[],[17040,16800,16992,32936,33320,32932,33316,32929,32930,33313,33314,33552,32976,9856,13824,6784,7296,9600,6720,16736,9744,6288,32872,33064,32868,33060,33057,33058,32865,32866,10369,10753,10370,10754,10372,10376,10756,10760,6528,9792,16976,16784,32803,32812,32809,32810,32805,32806,32913,33297,32914,33298,32916,32920,33300,33304,16720,6273,9729,6274,9730,6276,6280,9732,9736,9984,6336,22592],[33360]⟩]
theorem check1 : run base page1 out0 = some out1 := by decide +kernel

noncomputable def page2 : List Op := [
  .image [0,1,2,3,4,5,8,9,6,7,12,13,10,11,14,15] [33360],
  .enter 32880,
  .pay ⟨49,[0,0,0,0,14,18,14,9,5,9,9,14,4,9,13,23],8,41,[]⟩,
  .image [0,1,2,3,4,5,8,9,6,7,12,13,10,11,14,15] [32880],
  .enter 6240,
  .pay ⟨116,[0,0,0,0,10,37,25,26,15,17,10,35,25,34,36,49],30,96,[]⟩,
  .image [0,1,2,3,4,5,8,9,6,7,12,13,10,11,14,15] [6240],
  .enter 33120,
  .pay ⟨47,[0,0,0,0,8,17,16,9,16,9,3,11,3,11,12,22],8,39,[]⟩,
  .enter 6304,
  .pay ⟨199,[0,0,0,0,26,55,26,55,6,32,37,66,29,52,63,95],49,155,[28928]⟩,
  .image [0,1,2,3,4,5,8,9,6,7,12,13,10,11,14,15] [6304],
  .enter 32818,
  .pay ⟨136,[0,15,0,0,24,37,12,25,12,25,18,39,18,39,49,60],39,115,[]⟩,
  .image [1,0,2,3,4,5,6,7,8,9,10,11,12,13,14,15] [32818],
  .image [0,2,1,3,4,5,6,7,8,9,10,11,12,13,14,15] [32818],
  .image [0,1,3,2,4,5,6,7,8,9,10,11,12,13,14,15] [32820],
  .enter 37008,
  .pay ⟨234,[0,0,0,0,41,62,18,53,23,35,31,72,41,59,84,104],68,197,[]⟩,
  .image [0,1,2,3,4,5,8,9,6,7,12,13,10,11,14,15] [37008],
  .enter 24840,
  .pay ⟨1417,[54,54,54,162,155,328,126,299,216,227,303,458,141,476,563,516],303,1201,[36904]⟩,
  .image [0,1,3,2,4,5,6,7,8,9,10,11,12,13,14,15] [24840],
  .image [0,1,2,3,4,5,8,9,6,7,12,13,10,11,14,15] [24836,24840],
  .image [0,2,1,3,4,5,6,7,8,9,10,11,12,13,14,15] [18500,24836],
  .image [1,0,2,3,4,5,6,7,8,9,10,11,12,13,14,15] [18498,24834],
  .enter 36898,
  .pay ⟨1107,[0,153,0,0,153,306,79,232,56,209,138,347,222,301,360,495],306,939,[]⟩,
  .image [1,0,2,3,4,5,6,7,8,9,10,11,12,13,14,15] [36898],
  .image [0,1,2,3,4,5,8,9,6,7,12,13,10,11,14,15] [36897,36898],
  .image [0,2,1,3,4,5,6,7,8,9,10,11,12,13,14,15] [33826,36898],
  .image [0,1,3,2,4,5,6,7,8,9,10,11,12,13,14,15] [33828,36900],
  .enter 18752,
  .pay ⟨46,[0,0,0,0,6,10,9,13,9,10,3,15,9,15,13,18],9,37,[]⟩,
  .image [0,1,2,3,4,5,8,9,6,7,12,13,10,11,14,15] [18752],
  .enter 33888,
  .pay ⟨131,[0,0,0,0,20,43,38,28,12,28,38,32,4,36,32,59],29,111,[]⟩,
  .image [0,1,2,3,4,5,8,9,6,7,12,13,10,11,14,15] [33888],
  .enter 34080,
  .pay ⟨109,[0,0,0,0,15,32,10,20,22,25,22,30,7,32,32,47],30,94,[28928]⟩,
  .image [0,1,2,3,4,5,8,9,6,7,12,13,10,11,14,15] [34080],
  .pay ⟨623,[0,0,0,0,77,150,46,119,46,119,81,204,81,204,235,254],219,558,[33936,37392]⟩
]
noncomputable def out2 : List Frame := []
theorem check2 : run base page2 out1 = some out2 := by decide +kernel

noncomputable def pages : List (List Op) := [page0,page1,page2]
theorem certified : Certified base pages :=
  ⟨by decide +kernel, .more check0 (.more check1 (.more check2 (.nil)))⟩
end Heavy.AllLow.R_756
namespace Heavy.AllLow.R_757
set_option maxHeartbeats 6000000
set_option maxRecDepth 16384
noncomputable def base : List Nat := [10288,19712,25216,36352,41280,61440]

noncomputable def page0 : List Op := [
  .pay ⟨121,[0,0,0,0,10,10,3,24,27,27,27,37,27,64,51,30],30,91,[]⟩
]
noncomputable def out0 : List Frame := []
theorem check0 : run base page0 [initial] = some out0 := by decide +kernel

noncomputable def pages : List (List Op) := [page0]
theorem certified : Certified base pages :=
  ⟨by decide +kernel, .more check0 (.nil)⟩
end Heavy.AllLow.R_757
namespace Heavy.AllLow.R_758
set_option maxHeartbeats 6000000
set_option maxRecDepth 16384
noncomputable def base : List Nat := [10288,22592,25856,35200,36352,61440]

noncomputable def page0 : List Op := [
  .pay ⟨236,[0,0,0,0,26,26,26,43,46,43,46,112,69,72,72,86],52,184,[]⟩
]
noncomputable def out0 : List Frame := []
theorem check0 : run base page0 [initial] = some out0 := by decide +kernel

noncomputable def pages : List (List Op) := [page0]
theorem certified : Certified base pages :=
  ⟨by decide +kernel, .more check0 (.nil)⟩
end Heavy.AllLow.R_758
namespace Heavy.AllLow.R_759
set_option maxHeartbeats 6000000
set_option maxRecDepth 16384
noncomputable def base : List Nat := [10288,22592,36096,36352,57472,61440]

noncomputable def page0 : List Op := [
  .pay ⟨34,[0,0,0,0,6,6,6,0,3,3,6,12,13,13,13,13],9,25,[]⟩
]
noncomputable def out0 : List Frame := []
theorem check0 : run base page0 [initial] = some out0 := by decide +kernel

noncomputable def pages : List (List Op) := [page0]
theorem certified : Certified base pages :=
  ⟨by decide +kernel, .more check0 (.nil)⟩
end Heavy.AllLow.R_759
namespace Heavy.AllLow.R_760
set_option maxHeartbeats 6000000
set_option maxRecDepth 16384
noncomputable def base : List Nat := [10288,25152,36352,42112,51456,61440]

noncomputable def page0 : List Op := [
  .pay ⟨89,[0,0,0,0,13,13,13,13,0,17,17,17,21,47,34,38],25,64,[]⟩
]
noncomputable def out0 : List Frame := []
theorem check0 : run base page0 [initial] = some out0 := by decide +kernel

noncomputable def pages : List (List Op) := [page0]
theorem certified : Certified base pages :=
  ⟨by decide +kernel, .more check0 (.nil)⟩
end Heavy.AllLow.R_760
