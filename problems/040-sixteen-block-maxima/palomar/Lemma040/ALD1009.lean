module

public import Lemma040.Route

@[expose] public section

namespace Heavy.AllLow.R_1009
set_option maxHeartbeats 6000000
set_option maxRecDepth 16384
noncomputable def base : List Nat := [16944,17600,34560,55296,59392,61440]

noncomputable def page0 : List Op := [
  .pay ⟨38,[0,0,0,0,4,4,4,4,4,8,8,7,7,7,22,18],12,26,[]⟩
]
noncomputable def out0 : List Frame := []
theorem check0 : run base page0 [initial] = some out0 := by decide +kernel

noncomputable def pages : List (List Op) := [page0]
theorem certified : Certified base pages :=
  ⟨by decide +kernel, .more check0 (.nil)⟩
end Heavy.AllLow.R_1009
namespace Heavy.AllLow.R_1010
set_option maxHeartbeats 6000000
set_option maxRecDepth 16384
noncomputable def base : List Nat := [16944,26688,35584,41600,52224,61440]

noncomputable def page0 : List Op := [
  .pay ⟨43,[0,0,0,0,6,6,6,6,6,12,0,6,13,19,19,19],12,31,[]⟩
]
noncomputable def out0 : List Frame := []
theorem check0 : run base page0 [initial] = some out0 := by decide +kernel

noncomputable def pages : List (List Op) := [page0]
theorem certified : Certified base pages :=
  ⟨by decide +kernel, .more check0 (.nil)⟩
end Heavy.AllLow.R_1010
namespace Heavy.AllLow.R_1011
set_option maxHeartbeats 6000000
set_option maxRecDepth 16384
noncomputable def base : List Nat := [16976,24736,35008,49920,52224,61440]

noncomputable def page0 : List Op := [
  .pay ⟨39,[0,0,0,0,10,10,10,10,0,10,10,10,0,10,20,10],9,30,[]⟩
]
noncomputable def out0 : List Frame := []
theorem check0 : run base page0 [initial] = some out0 := by decide +kernel

noncomputable def pages : List (List Op) := [page0]
theorem certified : Certified base pages :=
  ⟨by decide +kernel, .more check0 (.nil)⟩
end Heavy.AllLow.R_1011
namespace Heavy.AllLow.R_1012
set_option maxHeartbeats 6000000
set_option maxRecDepth 16384
noncomputable def base : List Nat := [16992,17280,35136,45568,52224,61440]

noncomputable def page0 : List Op := [
  .pay ⟨195,[0,0,0,0,0,32,35,32,35,64,32,35,55,55,64,90],41,154,[]⟩
]
noncomputable def out0 : List Frame := []
theorem check0 : run base page0 [initial] = some out0 := by decide +kernel

noncomputable def pages : List (List Op) := [page0]
theorem certified : Certified base pages :=
  ⟨by decide +kernel, .more check0 (.nil)⟩
end Heavy.AllLow.R_1012
namespace Heavy.AllLow.R_1013
set_option maxHeartbeats 6000000
set_option maxRecDepth 16384
noncomputable def base : List Nat := [16992,17792,33104,38400,59392,61440]

noncomputable def page0 : List Op := [
  .pay ⟨113,[0,0,0,0,8,27,35,27,35,27,27,0,27,27,54,35],24,89,[]⟩
]
noncomputable def out0 : List Frame := []
theorem check0 : run base page0 [initial] = some out0 := by decide +kernel

noncomputable def pages : List (List Op) := [page0]
theorem certified : Certified base pages :=
  ⟨by decide +kernel, .more check0 (.nil)⟩
end Heavy.AllLow.R_1013
namespace Heavy.AllLow.R_1014
set_option maxHeartbeats 6000000
set_option maxRecDepth 16384
noncomputable def base : List Nat := [16992,21760,33664,36352,59392,61440]

noncomputable def page0 : List Op := [
  .pay ⟨134,[0,0,0,0,0,26,26,26,27,52,27,26,27,26,53,52],29,105,[]⟩
]
noncomputable def out0 : List Frame := []
theorem check0 : run base page0 [initial] = some out0 := by decide +kernel

noncomputable def pages : List (List Op) := [page0]
theorem certified : Certified base pages :=
  ⟨by decide +kernel, .more check0 (.nil)⟩
end Heavy.AllLow.R_1014
namespace Heavy.AllLow.R_1015
set_option maxHeartbeats 6000000
set_option maxRecDepth 16384
noncomputable def base : List Nat := [16992,25856,35584,41600,52224,61440]

noncomputable def page0 : List Op := [
  .pay ⟨86,[0,0,0,0,0,8,8,0,27,35,27,27,0,27,35,27],24,62,[]⟩
]
noncomputable def out0 : List Frame := []
theorem check0 : run base page0 [initial] = some out0 := by decide +kernel

noncomputable def pages : List (List Op) := [page0]
theorem certified : Certified base pages :=
  ⟨by decide +kernel, .more check0 (.nil)⟩
end Heavy.AllLow.R_1015
namespace Heavy.AllLow.R_1016
set_option maxHeartbeats 6000000
set_option maxRecDepth 16384
noncomputable def base : List Nat := [16992,32856,43520,49536,52224,61440]

noncomputable def page0 : List Op := [
  .pay ⟨158,[0,0,0,14,14,33,47,3,3,33,33,33,33,33,69,83],42,116,[]⟩
]
noncomputable def out0 : List Frame := []
theorem check0 : run base page0 [initial] = some out0 := by decide +kernel

noncomputable def pages : List (List Op) := [page0]
theorem certified : Certified base pages :=
  ⟨by decide +kernel, .more check0 (.nil)⟩
end Heavy.AllLow.R_1016
namespace Heavy.AllLow.R_1017
set_option maxHeartbeats 6000000
set_option maxRecDepth 16384
noncomputable def base : List Nat := [16992,35584,37952,41600,52224,61440]

noncomputable def page0 : List Op := [
  .pay ⟨63,[0,0,0,0,0,11,15,4,4,15,15,15,15,15,22,34],18,45,[]⟩
]
noncomputable def out0 : List Frame := []
theorem check0 : run base page0 [initial] = some out0 := by decide +kernel

noncomputable def pages : List (List Op) := [page0]
theorem certified : Certified base pages :=
  ⟨by decide +kernel, .more check0 (.nil)⟩
end Heavy.AllLow.R_1017
namespace Heavy.AllLow.R_1018
set_option maxHeartbeats 6000000
set_option maxRecDepth 16384
noncomputable def base : List Nat := [17040,21536,33984,34560,59392,61440]

noncomputable def page0 : List Op := [
  .enter 9236,
  .pay ⟨469,[0,0,60,0,94,114,54,88,54,88,168,0,165,111,199,159],102,367,[]⟩,
  .image [0,2,1,3,4,5,6,7,8,9,10,11,12,13,14,15] [9236],
  .image [1,0,2,3,4,5,6,7,8,9,10,11,12,13,14,15] [9234],
  .image [0,1,3,2,4,5,6,7,8,9,10,11,12,13,14,15] [9236],
  .enter 6720,
  .pay ⟨24,[0,0,0,0,3,2,4,4,5,7,6,4,6,6,10,10],5,19,[]⟩,
  .image [0,1,2,3,4,5,8,9,6,7,10,11,12,13,14,15] [6720],
  .enter 32824,
  .pay ⟨161,[0,0,0,27,38,27,21,32,21,32,42,0,48,48,59,69],33,128,[]⟩,
  .image [0,1,3,2,4,5,6,7,8,9,10,11,12,13,14,15] [32824],
  .image [0,2,1,3,4,5,6,7,8,9,10,11,12,13,14,15] [32820],
  .image [1,0,2,3,4,5,6,7,8,9,10,11,12,13,14,15] [32818],
  .enter 32932,
  .pay ⟨97,[0,0,15,0,13,24,9,28,15,19,24,0,33,24,37,39],21,76,[]⟩,
  .image [0,2,1,3,4,5,6,7,8,9,10,11,12,13,14,15] [32932],
  .image [0,1,2,3,4,5,8,9,6,7,10,11,12,13,14,15] [32930,32932],
  .image [1,0,2,3,4,5,6,7,8,9,10,11,12,13,14,15] [32930,33314],
  .image [0,1,3,2,4,5,6,7,8,9,10,11,12,13,14,15] [32932,33316],
  .enter 17418,
  .enter 18752,
  .pay ⟨68,[0,3,0,3,8,12,12,14,12,14,21,12,15,15,32,21],12,53,[]⟩,
  .enter 9345,
  .pay ⟨168,[20,12,1,12,27,32,26,46,29,29,59,12,43,43,66,51],26,138,[9732]⟩,
  .image [2,1,0,3,4,5,6,7,8,9,10,11,12,13,14,15] [9345],
  .image [0,1,2,3,4,5,8,9,6,7,10,11,12,13,14,15] [9345,9348],
  .enter 11392,
  .pay ⟨144,[0,0,0,0,15,15,37,52,10,25,62,37,15,37,52,47],30,114,[]⟩,
  .image [0,1,2,3,4,5,8,9,6,7,10,11,12,13,14,15] [11392],
  .bundle [16712,16706] 16712 ⟨34,[0,6,0,6,6,3,6,6,6,6,9,3,7,7,16,13],6,28,[17413]⟩,
  .enter 9352,
  .pay ⟨1152,[0,105,0,179,174,138,95,274,132,237,401,5,357,298,467,382],279,873,[17413]⟩,
  .image [0,3,2,1,4,5,6,7,8,9,10,11,12,13,14,15] [9352],
  .image [0,1,2,3,4,5,8,9,6,7,10,11,12,13,14,15] [9346,9352],
  .enter 11280,
  .pay ⟨69,[0,1,0,1,14,19,7,14,7,14,27,14,19,14,27,21],14,55,[17413]⟩,
  .enter 16705,
  .pay ⟨229,[42,30,0,30,48,30,48,48,48,48,66,30,61,61,91,67],12,187,[]⟩,
  .image [2,1,0,3,4,5,6,7,8,9,10,11,12,13,14,15] [16705],
  .pay ⟨133,[0,0,0,0,24,24,18,24,18,24,42,0,55,31,61,49],36,103,[]⟩,
  .image [1,0,2,3,4,5,6,7,8,9,10,11,12,13,14,15] [17418],
  .image [0,1,3,2,4,5,6,7,8,9,10,11,12,13,14,15] [17417,17418],
  .image [0,2,1,3,4,5,6,7,8,9,10,11,12,13,14,15] [17413,17418],
  .enter 9352,
  .pay ⟨344,[0,0,0,39,50,75,36,89,51,65,126,12,114,90,140,102],78,278,[8800,16712]⟩,
  .image [0,1,3,2,4,5,6,7,8,9,10,11,12,13,14,15] [9352],
  .image [0,1,2,3,4,5,8,9,6,7,10,11,12,13,14,15] [9348,9352],
  .image [0,2,1,3,4,5,6,7,8,9,10,11,12,13,14,15] [9348,9732],
  .image [1,0,2,3,4,5,6,7,8,9,10,11,12,13,14,15] [9346,9730],
  .enter 8608,
  .pay ⟨37,[0,0,0,0,10,6,4,10,10,10,10,0,9,9,15,13],8,29,[]⟩,
  .image [0,1,2,3,4,5,8,9,6,7,10,11,12,13,14,15] [8608],
  .enter 16706,
  .pay ⟨694,[0,36,0,0,127,147,114,127,114,127,225,3,294,150,313,228],156,541,[]⟩,
  .image [1,0,2,3,4,5,6,7,8,9,10,11,12,13,14,15] [16706],
  .image [0,2,1,3,4,5,6,7,8,9,10,11,12,13,14,15] [16706],
  .image [0,1,3,2,4,5,6,7,8,9,10,11,12,13,14,15] [16708],
  .pay ⟨22,[0,0,0,0,4,3,3,4,3,4,6,1,8,6,10,9],6,17,[]⟩
]
noncomputable def out0 : List Frame := []
theorem check0 : run base page0 [initial] = some out0 := by decide +kernel

noncomputable def pages : List (List Op) := [page0]
theorem certified : Certified base pages :=
  ⟨by decide +kernel, .more check0 (.nil)⟩
end Heavy.AllLow.R_1018
namespace Heavy.AllLow.R_1019
set_option maxHeartbeats 6000000
set_option maxRecDepth 16384
noncomputable def base : List Nat := [17040,25856,35200,36352,49248,61440]

noncomputable def page0 : List Op := [
  .pay ⟨237,[0,0,0,0,27,18,18,55,55,55,55,83,55,55,100,101],54,183,[]⟩
]
noncomputable def out0 : List Frame := []
theorem check0 : run base page0 [initial] = some out0 := by decide +kernel

noncomputable def pages : List (List Op) := [page0]
theorem certified : Certified base pages :=
  ⟨by decide +kernel, .more check0 (.nil)⟩
end Heavy.AllLow.R_1019
