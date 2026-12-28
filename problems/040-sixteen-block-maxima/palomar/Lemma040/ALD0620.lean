module

public import Lemma040.Route

@[expose] public section

namespace Heavy.AllLow.R_620
set_option maxHeartbeats 6000000
set_option maxRecDepth 16384
noncomputable def base : List Nat := [9312,16800,33216,50688,59392,61440]

noncomputable def page0 : List Op := [
  .enter 8976,
  .pay ⟨6,[0,0,0,0,2,1,1,1,2,2,2,0,1,2,2,2],1,5,[]⟩,
  .image [0,1,2,3,4,5,6,8,7,9,10,11,12,13,14,15] [8976],
  .image [0,1,2,4,3,5,6,7,8,9,10,11,12,13,14,15] [8848,8976],
  .image [0,1,3,2,4,5,6,7,8,9,10,11,12,13,14,15] [8840,8968],
  .image [0,2,1,3,4,5,6,7,8,9,10,11,12,13,14,15] [8836,8964],
  .image [1,0,2,3,4,5,6,7,8,9,10,11,12,13,14,15] [8834,8962],
  .enter 16468,
  .pay ⟨284,[0,0,39,0,39,52,78,52,52,1,40,0,75,114,128,115],78,206,[]⟩,
  .image [0,2,1,3,4,5,6,7,8,9,10,11,12,13,14,15] [16468],
  .image [0,1,2,4,3,5,6,7,8,9,10,11,12,13,14,15] [16466,16468],
  .image [0,1,2,3,4,6,5,7,8,9,10,11,12,13,15,14] [16458,16460,16466,16468],
  .image [1,0,2,3,4,5,6,7,8,9,10,11,12,13,14,15] [16458,16466,32810,32818],
  .image [0,1,3,2,4,5,6,7,8,9,10,11,12,13,14,15] [16457,16458,16468,32809,32810,32820],
  .image [0,2,1,3,4,5,6,7,8,9,10,11,12,13,14,15] [16453,32805],
  .enter 7296,
  .pay ⟨41,[0,0,0,0,0,7,7,11,7,1,8,8,8,19,16,16],10,31,[]⟩,
  .image [0,1,2,3,4,5,6,8,7,9,10,11,12,13,14,15] [7296],
  .pay ⟨117,[0,0,0,0,0,21,21,21,21,11,32,11,11,43,54,54],42,86,[]⟩
]
noncomputable def out0 : List Frame := []
theorem check0 : run base page0 [initial] = some out0 := by decide +kernel

noncomputable def pages : List (List Op) := [page0]
theorem certified : Certified base pages :=
  ⟨by decide +kernel, .more check0 (.nil)⟩
end Heavy.AllLow.R_620
namespace Heavy.AllLow.R_621
set_option maxHeartbeats 6000000
set_option maxRecDepth 16384
noncomputable def base : List Nat := [9312,16976,24960,43520,52224,61440]

noncomputable def page0 : List Op := [
  .pay ⟨58,[0,0,0,0,7,7,14,6,6,14,14,14,10,23,23,24],14,44,[]⟩
]
noncomputable def out0 : List Frame := []
theorem check0 : run base page0 [initial] = some out0 := by decide +kernel

noncomputable def pages : List (List Op) := [page0]
theorem certified : Certified base pages :=
  ⟨by decide +kernel, .more check0 (.nil)⟩
end Heavy.AllLow.R_621
namespace Heavy.AllLow.R_622
set_option maxHeartbeats 6000000
set_option maxRecDepth 16384
noncomputable def base : List Nat := [9312,17792,33104,38400,59392,61440]

noncomputable def page0 : List Op := [
  .enter 17432,
  .pay ⟨305,[0,0,0,36,56,48,68,36,56,84,120,18,87,69,93,125],60,245,[]⟩,
  .image [0,1,3,2,4,5,6,7,8,9,10,11,12,13,14,15] [17432],
  .image [0,1,2,3,4,7,8,5,6,9,10,11,12,14,13,15] [17428,17432],
  .image [0,2,1,3,4,5,6,7,8,9,10,11,12,13,14,15] [9236,17428],
  .image [1,0,2,3,4,5,6,7,8,9,10,11,12,13,14,15] [9234,17426],
  .enter 7184,
  .pay ⟨89,[0,0,0,0,15,13,19,13,19,21,35,9,30,22,22,36],18,71,[]⟩,
  .enter 6336,
  .pay ⟨159,[0,0,0,0,16,24,49,38,30,24,38,24,48,48,53,64],33,126,[]⟩,
  .image [0,1,2,3,4,7,8,5,6,9,10,11,12,14,13,15] [6336],
  .enter 33802,
  .bundle [8962,8968] 8962 ⟨83,[0,9,0,9,9,18,27,11,20,9,29,0,21,30,23,30],15,68,[]⟩,
  .image [0,1,2,3,4,7,8,5,6,9,10,11,12,14,13,15] [8962,8968],
  .enter 32932,
  .pay ⟨38,[0,5,7,5,7,8,8,8,8,5,11,5,10,11,11,15],2,31,[]⟩,
  .image [2,1,0,3,4,5,6,7,8,9,10,11,12,13,14,15] [32932],
  .enter 32936,
  .pay ⟨60,[0,10,0,11,4,11,14,11,14,10,20,2,13,15,15,28],10,50,[33797]⟩,
  .image [0,3,2,1,4,5,6,7,8,9,10,11,12,13,14,15] [32936],
  .pay ⟨422,[0,0,0,0,38,57,95,57,95,90,147,33,123,123,123,194],114,341,[]⟩,
  .image [1,0,2,3,4,5,6,7,8,9,10,11,12,13,14,15] [33802],
  .image [0,1,3,2,4,5,6,7,8,9,10,11,12,13,14,15] [33801,33802],
  .image [0,2,1,3,4,5,6,7,8,9,10,11,12,13,14,15] [33797,33802],
  .enter 16964,
  .enter 8962,
  .pay ⟨29,[0,4,4,0,4,4,8,4,8,8,8,2,7,9,9,9],4,25,[]⟩,
  .image [1,0,2,3,4,5,6,7,8,9,10,11,12,13,14,15] [8962],
  .image [0,3,2,1,4,5,6,7,8,9,10,11,12,13,14,15] [8962],
  .enter 16944,
  .pay ⟨193,[0,0,25,0,38,38,42,33,50,46,50,0,46,63,71,63],34,159,[]⟩,
  .pay ⟨307,[0,0,22,0,29,38,78,71,89,71,109,11,82,82,104,111],65,253,[32932]⟩,
  .image [0,2,1,3,4,5,6,7,8,9,10,11,12,13,14,15] [16964],
  .image [0,1,2,3,4,7,8,5,6,9,10,11,12,14,13,15] [16962,16964],
  .image [1,0,2,3,4,5,6,7,8,9,10,11,12,13,14,15] [8962,16962],
  .image [0,1,3,2,4,5,6,7,8,9,10,11,12,13,14,15] [8964,16964],
  .enter 32936,
  .pay ⟨250,[0,0,0,15,28,42,55,42,55,57,84,0,99,69,69,112],54,196,[]⟩,
  .image [0,1,3,2,4,5,6,7,8,9,10,11,12,13,14,15] [32936],
  .image [0,2,1,3,4,5,6,7,8,9,10,11,12,13,14,15] [32932],
  .image [1,0,2,3,4,5,6,7,8,9,10,11,12,13,14,15] [32930],
  .pay ⟨133,[0,0,0,0,12,18,30,18,30,18,36,12,37,49,49,61],36,109,[8848,16944]⟩
]
noncomputable def out0 : List Frame := []
theorem check0 : run base page0 [initial] = some out0 := by decide +kernel

noncomputable def pages : List (List Op) := [page0]
theorem certified : Certified base pages :=
  ⟨by decide +kernel, .more check0 (.nil)⟩
end Heavy.AllLow.R_622
namespace Heavy.AllLow.R_623
set_option maxHeartbeats 6000000
set_option maxRecDepth 16384
noncomputable def base : List Nat := [9312,17792,36352,38400,59392,61440]

noncomputable def page0 : List Op := [
  .pay ⟨7,[0,0,0,0,0,1,1,1,1,1,2,1,2,3,3,3],2,5,[]⟩
]
noncomputable def out0 : List Frame := []
theorem check0 : run base page0 [initial] = some out0 := by decide +kernel

noncomputable def pages : List (List Op) := [page0]
theorem certified : Certified base pages :=
  ⟨by decide +kernel, .more check0 (.nil)⟩
end Heavy.AllLow.R_623
namespace Heavy.AllLow.R_624
set_option maxHeartbeats 6000000
set_option maxRecDepth 16384
noncomputable def base : List Nat := [9312,18048,18176,39936,59392,61440]

noncomputable def page0 : List Op := [
  .pay ⟨113,[0,0,0,0,0,15,15,9,9,18,43,25,25,40,43,50],30,83,[]⟩
]
noncomputable def out0 : List Frame := []
theorem check0 : run base page0 [initial] = some out0 := by decide +kernel

noncomputable def pages : List (List Op) := [page0]
theorem certified : Certified base pages :=
  ⟨by decide +kernel, .more check0 (.nil)⟩
end Heavy.AllLow.R_624
namespace Heavy.AllLow.R_625
set_option maxHeartbeats 6000000
set_option maxRecDepth 16384
noncomputable def base : List Nat := [9312,18048,20800,34560,59392,61440]

noncomputable def page0 : List Op := [
  .pay ⟨57,[0,0,0,0,0,7,13,13,13,13,20,0,23,17,23,17],14,43,[]⟩
]
noncomputable def out0 : List Frame := []
theorem check0 : run base page0 [initial] = some out0 := by decide +kernel

noncomputable def pages : List (List Op) := [page0]
theorem certified : Certified base pages :=
  ⟨by decide +kernel, .more check0 (.nil)⟩
end Heavy.AllLow.R_625
namespace Heavy.AllLow.R_626
set_option maxHeartbeats 6000000
set_option maxRecDepth 16384
noncomputable def base : List Nat := [9312,19968,34560,38016,59392,61440]

noncomputable def page0 : List Op := [
  .pay ⟨57,[0,0,0,0,0,7,7,7,11,18,25,18,7,18,18,18],14,43,[]⟩
]
noncomputable def out0 : List Frame := []
theorem check0 : run base page0 [initial] = some out0 := by decide +kernel

noncomputable def pages : List (List Op) := [page0]
theorem certified : Certified base pages :=
  ⟨by decide +kernel, .more check0 (.nil)⟩
end Heavy.AllLow.R_626
namespace Heavy.AllLow.R_627
set_option maxHeartbeats 6000000
set_option maxRecDepth 16384
noncomputable def base : List Nat := [9312,22592,36096,36352,57472,61440]

noncomputable def page0 : List Op := [
  .bundle [17426,17411,17414,17418,17425,17428,17432,17413,17417,17420] 17426 ⟨489,[65,65,65,65,65,75,130,65,67,67,144,134,130,140,195,144],20,404,[]⟩,
  .enter 17216,
  .pay ⟨304,[0,0,0,0,0,25,112,15,87,87,112,87,15,55,117,117],75,229,[]⟩,
  .enter 10260,
  .pay ⟨107,[0,0,15,0,15,15,15,0,6,6,27,27,35,50,35,47],30,77,[]⟩,
  .image [0,2,1,3,4,5,6,7,8,9,10,11,12,13,14,15] [10260],
  .image [0,1,2,4,3,5,6,7,8,9,10,11,12,13,14,15] [10258,10260],
  .image [1,0,2,3,4,5,6,7,8,9,10,11,12,13,14,15] [10250,10258],
  .image [0,1,3,2,4,5,6,7,8,9,10,11,12,13,14,15] [10249,10250,10260],
  .image [0,2,1,3,4,5,6,7,8,9,10,11,12,13,14,15] [10245],
  .enter 32850,
  .pay ⟨108,[0,15,0,0,15,10,25,0,9,9,28,18,35,45,35,53],30,78,[]⟩,
  .image [1,0,2,3,4,5,6,7,8,9,10,11,12,13,14,15] [32850],
  .image [0,1,2,4,3,5,6,7,8,9,10,11,12,13,14,15] [32849,32850],
  .image [0,2,1,3,4,5,6,7,8,9,10,11,12,13,14,15] [32842,32850],
  .image [0,1,3,2,4,5,6,7,8,9,10,11,12,13,14,15] [32841,32842,32852],
  .image [0,2,1,3,4,5,6,7,8,9,10,11,12,13,14,15] [32837],
  .enter 5264,
  .pay ⟨132,[0,0,0,0,35,10,20,35,6,6,57,22,45,45,45,47],30,102,[]⟩,
  .image [0,1,2,4,3,5,6,7,8,9,10,11,12,13,14,15] [5264],
  .image [0,1,3,2,4,5,6,7,8,9,10,11,12,13,14,15] [5256],
  .image [0,2,1,3,4,5,6,7,8,9,10,11,12,13,14,15] [5252],
  .image [1,0,2,3,4,5,6,7,8,9,10,11,12,13,14,15] [5250],
  .enter 17184,
  .pay ⟨125,[0,0,0,0,0,25,25,3,22,22,47,44,22,28,47,47],31,94,[]⟩,
  .pay ⟨51,[0,0,0,0,0,7,7,3,3,3,13,9,17,24,20,26],18,36,[]⟩
]
noncomputable def out0 : List Frame := []
theorem check0 : run base page0 [initial] = some out0 := by decide +kernel

noncomputable def pages : List (List Op) := [page0]
theorem certified : Certified base pages :=
  ⟨by decide +kernel, .more check0 (.nil)⟩
end Heavy.AllLow.R_627
namespace Heavy.AllLow.R_628
set_option maxHeartbeats 6000000
set_option maxRecDepth 16384
noncomputable def base : List Nat := [9312,24960,33104,43520,52224,61440]

noncomputable def page0 : List Op := [
  .pay ⟨26,[0,0,0,0,2,6,8,3,5,6,6,6,3,12,6,11],6,20,[]⟩
]
noncomputable def out0 : List Frame := []
theorem check0 : run base page0 [initial] = some out0 := by decide +kernel

noncomputable def pages : List (List Op) := [page0]
theorem certified : Certified base pages :=
  ⟨by decide +kernel, .more check0 (.nil)⟩
end Heavy.AllLow.R_628
namespace Heavy.AllLow.R_629
set_option maxHeartbeats 6000000
set_option maxRecDepth 16384
noncomputable def base : List Nat := [9312,24960,33216,43520,52224,61440]

noncomputable def page0 : List Op := [
  .pay ⟨28,[0,0,0,0,0,4,9,7,7,4,4,4,7,11,9,11],6,22,[]⟩
]
noncomputable def out0 : List Frame := []
theorem check0 : run base page0 [initial] = some out0 := by decide +kernel

noncomputable def pages : List (List Op) := [page0]
theorem certified : Certified base pages :=
  ⟨by decide +kernel, .more check0 (.nil)⟩
end Heavy.AllLow.R_629
namespace Heavy.AllLow.R_630
set_option maxHeartbeats 6000000
set_option maxRecDepth 16384
noncomputable def base : List Nat := [9312,24960,34560,43520,52224,61440]

noncomputable def page0 : List Op := [
  .pay ⟨177,[0,0,0,0,0,56,56,23,26,33,59,33,23,79,49,59],39,138,[]⟩
]
noncomputable def out0 : List Frame := []
theorem check0 : run base page0 [initial] = some out0 := by decide +kernel

noncomputable def pages : List (List Op) := [page0]
theorem certified : Certified base pages :=
  ⟨by decide +kernel, .more check0 (.nil)⟩
end Heavy.AllLow.R_630
namespace Heavy.AllLow.R_631
set_option maxHeartbeats 6000000
set_option maxRecDepth 16384
noncomputable def base : List Nat := [9312,33184,33216,50688,59392,61440]

noncomputable def page0 : List Op := [
  .pay ⟨302,[0,0,0,0,0,91,91,91,91,18,109,12,12,115,42,133],78,224,[]⟩
]
noncomputable def out0 : List Frame := []
theorem check0 : run base page0 [initial] = some out0 := by decide +kernel

noncomputable def pages : List (List Op) := [page0]
theorem certified : Certified base pages :=
  ⟨by decide +kernel, .more check0 (.nil)⟩
end Heavy.AllLow.R_631
namespace Heavy.AllLow.R_632
set_option maxHeartbeats 6000000
set_option maxRecDepth 16384
noncomputable def base : List Nat := [9376,17600,36352,38144,59392,61440]

noncomputable def page0 : List Op := [
  .pay ⟨161,[0,0,0,0,0,38,38,76,16,22,76,23,23,46,46,46],39,122,[]⟩
]
noncomputable def out0 : List Frame := []
theorem check0 : run base page0 [initial] = some out0 := by decide +kernel

noncomputable def pages : List (List Op) := [page0]
theorem certified : Certified base pages :=
  ⟨by decide +kernel, .more check0 (.nil)⟩
end Heavy.AllLow.R_632
namespace Heavy.AllLow.R_633
set_option maxHeartbeats 6000000
set_option maxRecDepth 16384
noncomputable def base : List Nat := [9376,24896,35200,43520,52224,61440]

noncomputable def page0 : List Op := [
  .pay ⟨412,[0,0,0,0,0,82,81,82,81,156,82,156,3,166,84,159],90,322,[]⟩
]
noncomputable def out0 : List Frame := []
theorem check0 : run base page0 [initial] = some out0 := by decide +kernel

noncomputable def pages : List (List Op) := [page0]
theorem certified : Certified base pages :=
  ⟨by decide +kernel, .more check0 (.nil)⟩
end Heavy.AllLow.R_633
namespace Heavy.AllLow.R_634
set_option maxHeartbeats 6000000
set_option maxRecDepth 16384
noncomputable def base : List Nat := [9376,30720,36096,36352,49344,61440]

noncomputable def page0 : List Op := [
  .pay ⟨81,[0,0,0,0,0,7,7,14,0,23,30,23,23,30,30,30],21,60,[]⟩
]
noncomputable def out0 : List Frame := []
theorem check0 : run base page0 [initial] = some out0 := by decide +kernel

noncomputable def pages : List (List Op) := [page0]
theorem certified : Certified base pages :=
  ⟨by decide +kernel, .more check0 (.nil)⟩
end Heavy.AllLow.R_634
namespace Heavy.AllLow.R_635
set_option maxHeartbeats 6000000
set_option maxRecDepth 16384
noncomputable def base : List Nat := [9376,33072,33216,50688,59392,61440]

noncomputable def page0 : List Op := [
  .pay ⟨164,[0,0,0,0,27,41,27,41,54,27,41,0,27,41,54,81],42,122,[]⟩
]
noncomputable def out0 : List Frame := []
theorem check0 : run base page0 [initial] = some out0 := by decide +kernel

noncomputable def pages : List (List Op) := [page0]
theorem certified : Certified base pages :=
  ⟨by decide +kernel, .more check0 (.nil)⟩
end Heavy.AllLow.R_635
namespace Heavy.AllLow.R_636
set_option maxHeartbeats 6000000
set_option maxRecDepth 16384
noncomputable def base : List Nat := [9376,34560,37056,43520,52224,61440]

noncomputable def page0 : List Op := [
  .pay ⟨74,[0,0,0,0,0,17,2,19,2,17,19,17,17,32,17,36],21,53,[]⟩
]
noncomputable def out0 : List Frame := []
theorem check0 : run base page0 [initial] = some out0 := by decide +kernel

noncomputable def pages : List (List Op) := [page0]
theorem certified : Certified base pages :=
  ⟨by decide +kernel, .more check0 (.nil)⟩
end Heavy.AllLow.R_636
namespace Heavy.AllLow.R_637
set_option maxHeartbeats 6000000
set_option maxRecDepth 16384
noncomputable def base : List Nat := [9408,13568,17280,43520,52224,61440]

noncomputable def page0 : List Op := [
  .pay ⟨105,[0,0,0,0,0,0,17,23,25,19,23,19,38,42,38,38],25,80,[]⟩
]
noncomputable def out0 : List Frame := []
theorem check0 : run base page0 [initial] = some out0 := by decide +kernel

noncomputable def pages : List (List Op) := [page0]
theorem certified : Certified base pages :=
  ⟨by decide +kernel, .more check0 (.nil)⟩
end Heavy.AllLow.R_637
namespace Heavy.AllLow.R_638
set_option maxHeartbeats 6000000
set_option maxRecDepth 16384
noncomputable def base : List Nat := [9408,13568,33184,43520,52224,61440]

noncomputable def page0 : List Op := [
  .pay ⟨59,[0,0,0,0,0,7,7,14,12,7,19,19,12,19,19,26],14,45,[]⟩
]
noncomputable def out0 : List Frame := []
theorem check0 : run base page0 [initial] = some out0 := by decide +kernel

noncomputable def pages : List (List Op) := [page0]
theorem certified : Certified base pages :=
  ⟨by decide +kernel, .more check0 (.nil)⟩
end Heavy.AllLow.R_638
namespace Heavy.AllLow.R_639
set_option maxHeartbeats 6000000
set_option maxRecDepth 16384
noncomputable def base : List Nat := [9408,14592,19968,36352,49536,61440]

noncomputable def page0 : List Op := [
  .pay ⟨92,[0,0,0,0,0,0,17,21,21,29,29,33,25,25,25,25],17,75,[]⟩
]
noncomputable def out0 : List Frame := []
theorem check0 : run base page0 [initial] = some out0 := by decide +kernel

noncomputable def pages : List (List Op) := [page0]
theorem certified : Certified base pages :=
  ⟨by decide +kernel, .more check0 (.nil)⟩
end Heavy.AllLow.R_639
namespace Heavy.AllLow.R_640
set_option maxHeartbeats 6000000
set_option maxRecDepth 16384
noncomputable def base : List Nat := [9408,17056,21760,36352,59392,61440]

noncomputable def page0 : List Op := [
  .pay ⟨27,[0,0,0,0,0,4,3,7,7,7,10,7,7,7,11,7],6,21,[]⟩
]
noncomputable def out0 : List Frame := []
theorem check0 : run base page0 [initial] = some out0 := by decide +kernel

noncomputable def pages : List (List Op) := [page0]
theorem certified : Certified base pages :=
  ⟨by decide +kernel, .more check0 (.nil)⟩
end Heavy.AllLow.R_640
namespace Heavy.AllLow.R_641
set_option maxHeartbeats 6000000
set_option maxRecDepth 16384
noncomputable def base : List Nat := [9408,17280,36352,38144,59392,61440]

noncomputable def page0 : List Op := [
  .pay ⟨53,[0,0,0,0,0,0,1,14,13,13,25,12,12,13,13,24],15,38,[]⟩
]
noncomputable def out0 : List Frame := []
theorem check0 : run base page0 [initial] = some out0 := by decide +kernel

noncomputable def pages : List (List Op) := [page0]
theorem certified : Certified base pages :=
  ⟨by decide +kernel, .more check0 (.nil)⟩
end Heavy.AllLow.R_641
namespace Heavy.AllLow.R_642
set_option maxHeartbeats 6000000
set_option maxRecDepth 16384
noncomputable def base : List Nat := [9408,18176,33440,39936,59392,61440]

noncomputable def page0 : List Op := [
  .pay ⟨24,[0,0,0,0,0,2,3,5,3,5,8,5,5,8,8,12],6,18,[]⟩
]
noncomputable def out0 : List Frame := []
theorem check0 : run base page0 [initial] = some out0 := by decide +kernel

noncomputable def pages : List (List Op) := [page0]
theorem certified : Certified base pages :=
  ⟨by decide +kernel, .more check0 (.nil)⟩
end Heavy.AllLow.R_642
namespace Heavy.AllLow.R_643
set_option maxHeartbeats 6000000
set_option maxRecDepth 16384
noncomputable def base : List Nat := [9408,18176,33664,39936,59392,61440]

noncomputable def page0 : List Op := [
  .pay ⟨142,[0,0,0,0,0,0,19,28,25,25,44,32,32,51,48,64],34,108,[]⟩
]
noncomputable def out0 : List Frame := []
theorem check0 : run base page0 [initial] = some out0 := by decide +kernel

noncomputable def pages : List (List Op) := [page0]
theorem certified : Certified base pages :=
  ⟨by decide +kernel, .more check0 (.nil)⟩
end Heavy.AllLow.R_643
namespace Heavy.AllLow.R_644
set_option maxHeartbeats 6000000
set_option maxRecDepth 16384
noncomputable def base : List Nat := [9408,18176,36352,37248,59392,61440]

noncomputable def page0 : List Op := [
  .pay ⟨13,[0,0,0,0,0,0,1,4,3,3,4,3,3,4,3,6],3,10,[]⟩
]
noncomputable def out0 : List Frame := []
theorem check0 : run base page0 [initial] = some out0 := by decide +kernel

noncomputable def pages : List (List Op) := [page0]
theorem certified : Certified base pages :=
  ⟨by decide +kernel, .more check0 (.nil)⟩
end Heavy.AllLow.R_644
namespace Heavy.AllLow.R_645
set_option maxHeartbeats 6000000
set_option maxRecDepth 16384
noncomputable def base : List Nat := [9408,18176,37248,43520,52224,61440]

noncomputable def page0 : List Op := [
  .pay ⟨308,[0,0,0,0,0,0,41,62,75,75,116,75,48,89,102,123],69,239,[]⟩
]
noncomputable def out0 : List Frame := []
theorem check0 : run base page0 [initial] = some out0 := by decide +kernel

noncomputable def pages : List (List Op) := [page0]
theorem certified : Certified base pages :=
  ⟨by decide +kernel, .more check0 (.nil)⟩
end Heavy.AllLow.R_645
namespace Heavy.AllLow.R_646
set_option maxHeartbeats 6000000
set_option maxRecDepth 16384
noncomputable def base : List Nat := [9408,18816,37184,43520,52224,61440]

noncomputable def page0 : List Op := [
  .pay ⟨67,[0,0,0,0,0,0,20,20,10,10,20,20,10,20,20,30],17,50,[]⟩
]
noncomputable def out0 : List Frame := []
theorem check0 : run base page0 [initial] = some out0 := by decide +kernel

noncomputable def pages : List (List Op) := [page0]
theorem certified : Certified base pages :=
  ⟨by decide +kernel, .more check0 (.nil)⟩
end Heavy.AllLow.R_646
namespace Heavy.AllLow.R_647
set_option maxHeartbeats 6000000
set_option maxRecDepth 16384
noncomputable def base : List Nat := [9408,21760,33664,36352,59392,61440]

noncomputable def page0 : List Op := [
  .pay ⟨412,[0,0,0,0,0,0,82,82,81,156,163,156,84,85,84,159],90,322,[]⟩
]
noncomputable def out0 : List Frame := []
theorem check0 : run base page0 [initial] = some out0 := by decide +kernel

noncomputable def pages : List (List Op) := [page0]
theorem certified : Certified base pages :=
  ⟨by decide +kernel, .more check0 (.nil)⟩
end Heavy.AllLow.R_647
namespace Heavy.AllLow.R_648
set_option maxHeartbeats 6000000
set_option maxRecDepth 16384
noncomputable def base : List Nat := [9408,22656,25344,36096,36352,61440]

noncomputable def page0 : List Op := [
  .pay ⟨160,[0,0,0,0,0,0,7,28,45,45,52,45,21,73,66,45],42,118,[]⟩
]
noncomputable def out0 : List Frame := []
theorem check0 : run base page0 [initial] = some out0 := by decide +kernel

noncomputable def pages : List (List Op) := [page0]
theorem certified : Certified base pages :=
  ⟨by decide +kernel, .more check0 (.nil)⟩
end Heavy.AllLow.R_648
namespace Heavy.AllLow.R_649
set_option maxHeartbeats 6000000
set_option maxRecDepth 16384
noncomputable def base : List Nat := [9408,33120,37248,43520,52224,61440]

noncomputable def page0 : List Op := [
  .pay ⟨85,[0,0,0,0,0,11,21,21,11,10,21,21,21,31,21,42],22,63,[]⟩
]
noncomputable def out0 : List Frame := []
theorem check0 : run base page0 [initial] = some out0 := by decide +kernel

noncomputable def pages : List (List Op) := [page0]
theorem certified : Certified base pages :=
  ⟨by decide +kernel, .more check0 (.nil)⟩
end Heavy.AllLow.R_649
namespace Heavy.AllLow.R_650
set_option maxHeartbeats 6000000
set_option maxRecDepth 16384
noncomputable def base : List Nat := [9480,33072,33216,50688,59392,61440]

noncomputable def page0 : List Op := [
  .bundle [16646,16643,16645,17154,17156,8962,17153,33027,8961] 16646 ⟨37,[6,6,6,6,6,6,6,6,12,6,6,6,7,13,13,13],0,31,[]⟩,
  .bundle [17504,9376,9360] 17504 ⟨1873,[225,225,225,238,450,450,450,450,688,234,472,231,231,475,471,696],39,1609,[]⟩,
  .enter 8800,
  .pay ⟨29,[0,0,0,5,4,5,5,4,9,5,5,0,9,10,9,13],6,23,[]⟩,
  .image [0,1,2,3,5,4,6,7,8,9,10,11,12,13,14,15] [8800],
  .image [0,1,2,3,4,5,7,6,8,9,10,11,12,13,14,15] [8784,8800],
  .enter 32782,
  .pay ⟨206,[20,28,28,56,33,33,33,33,66,56,56,28,28,56,64,74],0,178,[]⟩,
  .image [1,0,2,3,4,5,6,7,8,9,10,11,12,13,14,15] [32782],
  .image [0,2,1,3,4,5,6,7,8,9,10,11,12,13,14,15] [32781],
  .enter 16488,
  .enter 33290,
  .pay ⟨581,[68,87,68,126,97,97,97,97,165,135,116,87,87,174,183,222],10,503,[]⟩,
  .image [1,0,2,3,4,5,6,7,8,9,10,11,12,13,14,15] [33290],
  .image [0,2,1,3,4,5,6,7,8,9,10,11,12,13,14,15] [33290],
  .enter 16472,
  .pay ⟨83,[0,0,0,21,17,17,17,0,32,11,15,1,10,15,28,39],23,60,[]⟩,
  .image [0,1,2,3,7,6,5,4,8,9,10,11,12,13,14,15] [16472],
  .pay ⟨46,[3,3,3,6,6,6,6,6,12,3,9,6,10,19,16,22],9,37,[16536]⟩,
  .image [0,1,2,3,5,4,6,7,8,9,10,11,12,13,14,15] [16488],
  .image [0,1,2,3,4,5,7,6,8,9,10,11,12,13,14,15] [16472,16488],
  .enter 16772,
  .bundle [16706,16705] 16706 ⟨6,[1,1,1,1,1,1,1,1,2,1,1,1,1,2,2,2],0,5,[]⟩,
  .bundle [16657,16658] 16657 ⟨19,[2,2,2,4,4,2,2,4,6,4,4,2,3,5,7,7],2,15,[]⟩,
  .image [0,1,2,3,5,4,6,7,8,9,10,11,12,13,14,15] [16657,16658],
  .enter 7424,
  .pay ⟨62,[0,0,4,8,6,6,4,8,23,8,17,9,9,17,21,27],14,48,[]⟩,
  .enter 6912,
  .pay ⟨1282,[0,0,111,160,126,126,111,222,535,249,169,249,249,418,369,495],267,1015,[]⟩,
  .pay ⟨107,[0,0,8,20,12,12,8,16,32,21,25,13,13,30,39,51],28,84,[]⟩,
  .image [0,1,2,3,4,5,7,6,8,9,10,11,12,13,14,15] [16772],
  .image [0,2,1,3,4,5,6,7,8,9,10,11,12,13,14,15] [16708,16772],
  .image [0,1,2,3,6,7,4,5,8,9,10,11,12,13,14,15] [16706,16708,16770,16772],
  .image [1,0,2,3,4,5,6,7,8,9,10,11,12,13,14,15] [16658,16674,16706,16770],
  .enter 6912,
  .pay ⟨254,[0,0,0,20,15,15,15,15,122,72,20,72,72,92,72,102],60,194,[]⟩,
  .enter 32810,
  .pay ⟨53,[0,6,0,10,6,12,6,6,16,6,10,6,7,17,19,25],12,41,[33797]⟩,
  .image [0,1,2,3,5,4,6,7,8,9,10,11,12,13,14,15] [32810],
  .image [0,1,2,3,6,7,4,5,8,9,10,11,12,13,14,15] [32794,32810],
  .image [1,0,2,3,4,5,6,7,8,9,10,11,12,13,14,15] [32794,32810,32842,32906],
  .image [0,2,1,3,4,5,6,7,8,9,10,11,12,13,14,15] [32794,32810,32842,32906],
  .pay ⟨34,[0,0,0,4,3,3,3,3,10,4,8,4,4,12,12,18],12,26,[]⟩
]
noncomputable def out0 : List Frame := []
theorem check0 : run base page0 [initial] = some out0 := by decide +kernel

noncomputable def pages : List (List Op) := [page0]
theorem certified : Certified base pages :=
  ⟨by decide +kernel, .more check0 (.nil)⟩
end Heavy.AllLow.R_650
namespace Heavy.AllLow.R_651
set_option maxHeartbeats 6000000
set_option maxRecDepth 16384
noncomputable def base : List Nat := [9480,33984,36352,41008,51456,61440]

noncomputable def page0 : List Op := [
  .enter 32781,
  .pay ⟨109,[15,13,15,28,18,18,18,18,28,15,33,30,15,33,30,40],0,96,[]⟩,
  .image [1,0,2,3,4,5,6,7,8,9,10,11,12,13,14,15] [32781],
  .image [0,2,1,3,4,5,6,7,8,9,10,11,12,13,14,15] [32781],
  .enter 32841,
  .enter 10306,
  .pay ⟨45,[6,6,0,8,6,6,12,6,9,6,14,13,6,14,7,19],6,39,[33030]⟩,
  .image [0,2,1,3,4,5,6,7,8,9,10,11,12,13,14,15] [10306],
  .enter 33030,
  .pay ⟨19,[4,3,3,4,3,3,4,3,6,3,6,3,3,6,3,7],0,17,[]⟩,
  .pay ⟨100,[12,0,0,19,12,12,24,12,19,12,31,24,12,31,24,48],21,79,[]⟩,
  .image [0,1,2,3,4,5,7,6,8,9,10,11,12,13,14,15] [32841],
  .image [1,0,2,3,4,5,6,7,8,9,10,11,12,13,14,15] [32841,32905],
  .image [0,1,2,3,6,7,4,5,8,12,13,14,9,10,11,15] [32841,32842,32905,32906],
  .image [0,2,1,3,4,5,6,7,8,9,10,11,12,13,14,15] [32794,32810,32842,32906],
  .bundle [33292,36876] 33292 ⟨57,[0,0,9,10,6,6,6,6,15,9,16,14,9,16,14,29],12,45,[33027]⟩,
  .image [0,2,1,3,4,5,6,7,8,9,10,11,12,13,14,15] [33292,36876],
  .image [1,0,2,3,4,5,6,7,8,9,10,11,12,13,14,15] [33290,36874],
  .enter 10308,
  .enter 10369,
  .pay ⟨119,[18,1,18,19,12,12,18,18,19,17,36,35,19,48,19,47],16,102,[]⟩,
  .image [1,0,2,3,4,5,6,7,8,9,10,11,12,13,14,15] [10369],
  .enter 17444,
  .pay ⟨170,[0,0,27,29,11,27,27,16,29,32,61,43,22,51,38,81],33,137,[]⟩,
  .image [0,1,2,3,5,4,6,7,8,9,10,11,12,13,14,15] [17444],
  .enter 9088,
  .pay ⟨139,[0,0,9,22,16,16,22,22,44,22,35,44,9,47,31,60],26,113,[40963]⟩,
  .bundle [33029,33030] 33029 ⟨98,[13,13,19,13,14,14,23,13,26,13,26,23,19,33,23,37],3,86,[]⟩,
  .enter 10400,
  .pay ⟨46,[0,0,7,7,3,10,7,7,7,7,14,14,8,18,8,18],7,39,[40963]⟩,
  .image [0,1,2,3,5,4,6,7,8,9,10,11,12,13,14,15] [10400],
  .enter 17488,
  .pay ⟨319,[0,0,36,47,47,36,83,36,47,23,106,59,72,119,83,131],58,261,[]⟩,
  .image [0,1,2,3,5,4,6,7,8,9,10,11,12,13,14,15] [17488],
  .pay ⟨377,[0,0,51,51,23,23,74,23,61,33,107,94,84,158,94,173],102,308,[]⟩,
  .image [0,1,2,3,4,5,7,6,8,9,10,11,12,13,14,15] [10308],
  .image [0,2,1,3,4,5,6,7,8,9,10,11,12,13,14,15] [10308,10372],
  .image [0,1,2,3,6,7,4,5,8,12,13,14,9,10,11,15] [10306,10308,10370,10372],
  .image [1,0,2,3,4,5,6,7,8,9,10,11,12,13,14,15] [10306,10370,17426,17442],
  .enter 10336,
  .pay ⟨490,[0,0,0,50,72,98,98,72,75,71,193,122,50,172,75,218],124,390,[]⟩,
  .image [0,1,2,3,4,5,7,6,8,9,10,11,12,13,14,15] [10336],
  .image [0,1,2,3,5,4,6,7,8,9,10,11,12,13,14,15] [10336,10400],
  .image [0,1,2,3,6,7,4,5,8,12,13,14,9,10,11,15] [10320,10336,10384,10400],
  .bundle [5408,5392,21536,17456,21520] 5408 ⟨45,[0,0,0,7,7,7,5,5,14,2,14,9,7,14,14,21],10,35,[]⟩,
  .image [0,1,2,3,6,7,4,5,8,12,13,14,9,10,11,15] [5392,5408,17456,21520,21536],
  .enter 17448,
  .pay ⟨163,[0,0,0,46,23,46,12,12,23,23,58,23,23,46,46,81],36,127,[]⟩,
  .image [0,1,2,3,5,4,6,7,8,9,10,11,12,13,14,15] [17448],
  .image [0,1,2,3,6,7,4,5,8,12,13,14,9,10,11,15] [17432,17448],
  .bundle [14464,14400] 14464 ⟨98,[0,0,0,20,9,9,20,20,20,11,31,20,20,40,20,40],18,80,[]⟩,
  .image [0,1,2,3,6,7,4,5,8,12,13,14,9,10,11,15] [14400,14464],
  .bundle [7184,7200] 7184 ⟨21,[0,0,0,2,3,3,2,2,4,3,7,5,3,8,5,10],6,17,[]⟩,
  .image [0,1,2,3,6,7,4,5,8,12,13,14,9,10,11,15] [7184,7200],
  .pay ⟨34,[0,0,0,4,3,3,3,3,10,3,10,9,3,10,9,18],12,28,[]⟩
]
noncomputable def out0 : List Frame := []
theorem check0 : run base page0 [initial] = some out0 := by decide +kernel

noncomputable def pages : List (List Op) := [page0]
theorem certified : Certified base pages :=
  ⟨by decide +kernel, .more check0 (.nil)⟩
end Heavy.AllLow.R_651
namespace Heavy.AllLow.R_652
set_option maxHeartbeats 6000000
set_option maxRecDepth 16384
noncomputable def base : List Nat := [9488,10784,41152,49920,52224,61440]

noncomputable def page0 : List Op := [
  .pay ⟨43,[0,0,0,0,8,8,3,3,8,8,8,8,15,19,15,18],9,34,[]⟩
]
noncomputable def out0 : List Frame := []
theorem check0 : run base page0 [initial] = some out0 := by decide +kernel

noncomputable def pages : List (List Op) := [page0]
theorem certified : Certified base pages :=
  ⟨by decide +kernel, .more check0 (.nil)⟩
end Heavy.AllLow.R_652
namespace Heavy.AllLow.R_653
set_option maxHeartbeats 6000000
set_option maxRecDepth 16384
noncomputable def base : List Nat := [9488,16800,33216,50688,59392,61440]

noncomputable def page0 : List Op := [
  .enter 16466,
  .pay ⟨61,[0,9,0,0,13,18,9,18,22,9,13,3,6,13,27,18],12,49,[]⟩,
  .image [0,1,2,3,4,6,5,7,8,9,10,11,12,13,15,14] [16466],
  .image [1,0,2,3,4,5,6,7,8,9,10,11,12,13,14,15] [16466,32818],
  .image [0,2,1,3,4,5,6,7,8,9,10,11,12,13,14,15] [16466,32818],
  .image [0,1,3,2,4,5,6,7,8,9,10,11,12,13,14,15] [16468,32820],
  .enter 7296,
  .pay ⟨130,[0,0,0,0,20,13,13,33,33,32,39,19,19,38,51,51],27,103,[]⟩,
  .enter 16646,
  .bundle [33033,16649] 33033 ⟨116,[14,14,14,14,23,14,14,28,42,23,23,14,14,28,42,42],9,93,[]⟩,
  .pay ⟨41,[0,3,3,0,9,3,6,9,12,9,9,3,8,11,17,17],9,32,[]⟩,
  .image [1,0,2,3,4,5,6,7,8,9,10,11,12,13,14,15] [16646],
  .image [0,1,3,2,4,5,6,7,8,9,10,11,12,13,14,15] [16645,16646],
  .image [0,1,2,3,4,6,5,7,8,9,10,11,12,13,15,14] [16645,16646,16649,16650],
  .image [0,2,1,3,4,5,6,7,8,9,10,11,12,13,14,15] [16645,16650,33029,33034],
  .enter 8800,
  .pay ⟨41,[0,0,0,0,13,7,7,7,14,13,13,2,4,13,13,13],8,33,[]⟩,
  .enter 8833,
  .pay ⟨202,[34,0,0,0,34,31,31,65,65,35,35,2,63,68,66,66],37,165,[]⟩,
  .image [1,0,2,3,4,5,6,7,8,9,10,11,12,13,14,15] [8833],
  .image [0,2,1,3,4,5,6,7,8,9,10,11,12,13,14,15] [8834],
  .image [0,1,3,2,4,5,6,7,8,9,10,11,12,13,14,15] [8836],
  .pay ⟨91,[0,0,0,0,15,9,9,18,24,15,21,6,19,31,40,40],27,70,[6912]⟩
]
noncomputable def out0 : List Frame := []
theorem check0 : run base page0 [initial] = some out0 := by decide +kernel

noncomputable def pages : List (List Op) := [page0]
theorem certified : Certified base pages :=
  ⟨by decide +kernel, .more check0 (.nil)⟩
end Heavy.AllLow.R_653
namespace Heavy.AllLow.R_654
set_option maxHeartbeats 6000000
set_option maxRecDepth 16384
noncomputable def base : List Nat := [9488,18816,24672,43520,52224,61440]

noncomputable def page0 : List Op := [
  .pay ⟨127,[0,0,0,0,29,15,15,10,39,29,29,39,14,58,39,43],30,97,[]⟩
]
noncomputable def out0 : List Frame := []
theorem check0 : run base page0 [initial] = some out0 := by decide +kernel

noncomputable def pages : List (List Op) := [page0]
theorem certified : Certified base pages :=
  ⟨by decide +kernel, .more check0 (.nil)⟩
end Heavy.AllLow.R_654
namespace Heavy.AllLow.R_655
set_option maxHeartbeats 6000000
set_option maxRecDepth 16384
noncomputable def base : List Nat := [9488,25216,35584,41056,52224,61440]

noncomputable def page0 : List Op := [
  .enter 5664,
  .pay ⟨173,[0,0,0,0,29,39,9,18,38,39,50,42,39,56,60,69],36,137,[]⟩,
  .image [0,1,2,3,4,6,5,7,8,9,10,11,12,13,14,15] [5664],
  .enter 16674,
  .pay ⟨43,[0,6,0,0,6,6,0,0,12,6,6,6,13,19,19,19],12,31,[]⟩,
  .image [0,1,2,3,4,6,5,7,8,9,10,11,12,13,14,15] [16674],
  .image [1,0,2,3,4,5,6,7,8,9,10,11,12,13,14,15] [16674,16706],
  .image [0,2,1,3,4,5,6,7,8,9,10,11,12,13,14,15] [16674,16706],
  .image [0,1,3,2,4,5,6,7,8,9,10,11,12,13,14,15] [16676,16708],
  .enter 32916,
  .pay ⟨98,[0,0,20,0,20,9,9,20,20,20,20,20,11,40,31,40],18,80,[]⟩,
  .image [0,2,1,3,4,5,6,7,8,9,10,11,12,13,14,15] [32916],
  .image [1,0,2,3,4,5,6,7,8,9,10,11,12,13,14,15] [32914],
  .image [0,1,3,2,4,5,6,7,8,9,10,11,12,13,14,15] [32916],
  .enter 10246,
  .pay ⟨157,[0,22,22,0,22,5,5,5,35,18,22,35,51,78,56,69],39,118,[10249]⟩,
  .image [1,0,2,3,4,5,6,7,8,9,10,11,12,13,14,15] [10246],
  .image [0,1,3,2,4,5,6,7,8,9,10,11,12,13,14,15] [10245,10246],
  .image [0,2,1,3,4,5,6,7,8,9,10,11,12,13,14,15] [10245,10250],
  .enter 33156,
  .pay ⟨138,[0,0,14,0,14,1,1,14,42,14,14,14,53,68,53,68],42,96,[]⟩,
  .image [0,2,1,3,4,5,6,7,8,9,10,11,12,13,14,15] [33156],
  .image [1,0,2,3,4,5,6,7,8,9,10,11,12,13,14,15] [33154],
  .image [0,1,3,2,4,5,6,7,8,9,10,11,12,13,14,15] [33156],
  .enter 10276,
  .pay ⟨153,[0,0,21,0,21,21,0,4,35,18,21,35,51,76,55,65],42,111,[]⟩,
  .image [0,1,2,3,4,6,5,7,8,9,10,11,12,13,14,15] [10276],
  .image [0,2,1,3,4,5,6,7,8,9,10,11,12,13,14,15] [10276,10308],
  .image [1,0,2,3,4,5,6,7,8,9,10,11,12,13,14,15] [10274,10306],
  .image [0,1,3,2,4,5,6,7,8,9,10,11,12,13,14,15] [10276,10308],
  .enter 10372,
  .pay ⟨314,[0,0,56,0,42,11,11,56,56,56,56,70,51,160,107,132],84,230,[]⟩,
  .image [0,2,1,3,4,5,6,7,8,9,10,11,12,13,14,15] [10372],
  .image [1,0,2,3,4,5,6,7,8,9,10,11,12,13,14,15] [10370],
  .image [0,1,3,2,4,5,6,7,8,9,10,11,12,13,14,15] [10372],
  .enter 16800,
  .pay ⟨75,[0,0,0,0,12,25,3,25,25,13,15,13,8,23,33,24],14,61,[]⟩,
  .image [0,1,2,3,4,6,5,7,8,9,10,11,12,13,14,15] [16800],
  .enter 32944,
  .pay ⟨255,[0,0,0,0,51,52,3,49,53,51,51,51,46,100,95,100],55,200,[]⟩,
  .image [0,1,2,3,4,6,5,7,8,9,10,11,12,13,14,15] [32944],
  .enter 16736,
  .pay ⟨230,[0,0,0,0,23,45,45,24,68,45,47,45,45,92,69,90],48,182,[]⟩,
  .enter 33184,
  .pay ⟨481,[0,0,0,0,69,107,88,107,127,127,89,59,39,196,147,186],119,382,[]⟩,
  .image [0,1,2,3,4,6,5,7,8,9,10,11,12,13,14,15] [33184],
  .enter 10400,
  .pay ⟨77,[0,0,0,0,11,15,0,15,15,15,18,22,7,33,25,29],22,62,[18512]⟩,
  .image [0,1,2,3,4,6,5,7,8,9,10,11,12,13,14,15] [10400],
  .pay ⟨239,[0,0,0,0,36,11,11,3,39,30,63,54,51,101,105,116],84,182,[10336]⟩
]
noncomputable def out0 : List Frame := []
theorem check0 : run base page0 [initial] = some out0 := by decide +kernel

noncomputable def pages : List (List Op) := [page0]
theorem certified : Certified base pages :=
  ⟨by decide +kernel, .more check0 (.nil)⟩
end Heavy.AllLow.R_655
namespace Heavy.AllLow.R_656
set_option maxHeartbeats 6000000
set_option maxRecDepth 16384
noncomputable def base : List Nat := [9488,33120,37248,43520,52224,61440]

noncomputable def page0 : List Op := [
  .pay ⟨122,[0,0,0,0,26,11,11,0,37,26,26,26,26,52,26,63],33,89,[]⟩
]
noncomputable def out0 : List Frame := []
theorem check0 : run base page0 [initial] = some out0 := by decide +kernel

noncomputable def pages : List (List Op) := [page0]
theorem certified : Certified base pages :=
  ⟨by decide +kernel, .more check0 (.nil)⟩
end Heavy.AllLow.R_656
namespace Heavy.AllLow.R_657
set_option maxHeartbeats 6000000
set_option maxRecDepth 16384
noncomputable def base : List Nat := [9488,33184,33216,50688,59392,61440]

noncomputable def page0 : List Op := [
  .enter 16650,
  .bundle [16645,33029] 16645 ⟨116,[14,14,14,14,23,14,14,28,42,23,23,14,14,28,42,42],9,93,[]⟩,
  .enter 6912,
  .pay ⟨691,[0,51,0,51,76,51,51,102,268,141,103,141,141,244,219,270],153,538,[]⟩,
  .enter 8840,
  .pay ⟨107,[0,0,0,15,15,6,6,27,27,15,15,0,35,50,35,47],30,77,[]⟩,
  .image [0,3,2,1,4,5,6,7,8,9,10,11,12,13,14,15] [8840],
  .enter 16496,
  .pay ⟨394,[36,36,36,36,97,87,87,87,133,72,82,36,36,82,123,159],30,328,[]⟩,
  .bundle [16705,16673,16708,16676] 16705 ⟨6,[1,1,1,1,1,1,1,1,2,1,1,1,1,2,2,2],0,5,[]⟩,
  .bundle [16532,16529,20740,20737] 16532 ⟨262,[33,33,33,33,64,33,33,66,70,60,64,33,60,64,93,93],6,223,[]⟩,
  .image [0,1,2,3,4,5,6,7,8,9,10,12,11,13,14,15] [20737,20740],
  .enter 32787,
  .pay ⟨285,[29,49,7,20,69,29,29,58,78,69,69,29,40,69,111,120],40,216,[]⟩,
  .image [0,3,2,1,4,5,6,7,8,9,10,11,12,13,14,15] [32787],
  .image [2,1,0,3,4,5,6,7,8,9,10,11,12,13,14,15] [32787,32793],
  .pay ⟨176,[0,18,0,18,36,15,15,30,51,36,39,15,32,50,68,80],42,137,[]⟩,
  .image [1,0,2,3,4,5,6,7,8,9,10,11,12,13,14,15] [16650],
  .image [0,1,3,2,4,5,6,7,8,9,10,11,12,13,14,15] [16649,16650],
  .image [0,2,1,3,4,5,6,7,8,9,10,11,12,13,14,15] [16645,16650],
  .enter 7296,
  .pay ⟨339,[0,0,0,0,45,17,17,99,79,45,110,65,65,110,110,144],85,254,[]⟩,
  .enter 8833,
  .pay ⟨107,[15,0,0,0,15,6,6,27,27,15,15,0,35,50,35,47],30,77,[]⟩,
  .image [1,0,2,3,4,5,6,7,8,9,10,11,12,13,14,15] [8833],
  .image [0,2,1,3,4,5,6,7,8,9,10,11,12,13,14,15] [8834],
  .image [0,1,3,2,4,5,6,7,8,9,10,11,12,13,14,15] [8836],
  .enter 16536,
  .bundle [32790,32787,32789] 32790 ⟨22,[3,3,3,3,6,3,3,6,6,3,6,3,4,7,7,7],0,19,[]⟩,
  .enter 16496,
  .pay ⟨151,[0,0,0,0,52,39,39,39,52,9,22,6,6,25,60,60],39,112,[]⟩,
  .enter 16706,
  .pay ⟨94,[0,15,0,12,19,9,15,21,31,12,19,9,9,25,33,39],21,73,[]⟩,
  .image [1,0,2,3,4,5,6,7,8,9,10,11,12,13,14,15] [16706],
  .image [0,1,2,3,4,6,5,7,8,9,10,11,12,13,14,15] [16705,16706],
  .image [0,2,1,3,4,5,6,7,8,9,10,11,12,13,14,15] [16674,16706],
  .enter 32818,
  .pay ⟨94,[0,15,0,9,22,15,9,18,25,15,22,9,9,25,33,42],21,73,[]⟩,
  .image [1,0,2,3,4,5,6,7,8,9,10,11,12,13,14,15] [32818],
  .image [0,1,2,3,4,6,5,7,8,9,10,11,12,13,14,15] [32817,32818],
  .image [0,2,1,3,4,5,6,7,8,9,10,11,12,13,14,15] [32818,32850],
  .pay ⟨185,[12,12,12,24,34,18,18,42,46,24,40,24,31,65,67,79],36,149,[17504]⟩,
  .image [0,1,3,2,4,5,6,7,8,9,10,11,12,13,14,15] [16536],
  .image [0,2,1,3,4,5,6,7,8,9,10,11,12,13,14,15] [16532],
  .image [1,0,2,3,4,5,6,7,8,9,10,11,12,13,14,15] [16530],
  .enter 32790,
  .pay ⟨226,[0,27,27,0,43,27,27,54,70,27,43,27,27,70,81,108],48,178,[32793,33801]⟩,
  .image [1,0,2,3,4,5,6,7,8,9,10,11,12,13,14,15] [32790],
  .image [0,1,3,2,4,5,6,7,8,9,10,11,12,13,14,15] [32789,32790],
  .image [0,2,1,3,4,5,6,7,8,9,10,11,12,13,14,15] [32789,32794],
  .enter 8800,
  .pay ⟨129,[0,0,0,0,25,25,25,25,50,26,26,2,23,50,26,51],28,101,[]⟩,
  .enter 6912,
  .pay ⟨872,[0,0,0,0,50,51,51,102,332,180,155,180,180,335,285,387],255,617,[]⟩,
  .pay ⟨85,[0,0,0,0,10,6,6,12,22,6,16,6,21,37,33,45],30,61,[16496]⟩
]
noncomputable def out0 : List Frame := []
theorem check0 : run base page0 [initial] = some out0 := by decide +kernel

noncomputable def pages : List (List Op) := [page0]
theorem certified : Certified base pages :=
  ⟨by decide +kernel, .more check0 (.nil)⟩
end Heavy.AllLow.R_657
namespace Heavy.AllLow.R_658
set_option maxHeartbeats 6000000
set_option maxRecDepth 16384
noncomputable def base : List Nat := [9488,33888,36352,45184,51456,61440]

noncomputable def page0 : List Op := [
  .enter 32824,
  .pay ⟨167,[0,0,0,18,34,30,12,0,34,12,40,30,43,59,61,85],48,119,[]⟩,
  .image [0,1,2,3,4,6,5,7,8,9,10,11,12,13,14,15] [32824],
  .image [0,1,3,2,4,5,6,7,8,9,10,11,12,13,14,15] [32824,32856],
  .image [0,2,1,3,4,5,6,7,8,9,10,11,12,13,14,15] [32820,32852],
  .image [1,0,2,3,4,5,6,7,8,9,10,11,12,13,14,15] [32818,32850],
  .bundle [6224,6192,10336] 6224 ⟨4,[0,0,0,0,1,1,1,0,1,0,1,1,1,1,1,2],1,3,[]⟩,
  .enter 10312,
  .pay ⟨29,[0,0,0,4,4,2,6,0,4,2,8,6,9,13,9,13],8,21,[]⟩,
  .image [0,1,2,3,4,6,5,7,8,9,10,11,12,13,14,15] [10312],
  .image [0,1,3,2,4,5,6,7,8,9,10,11,12,13,14,15] [10280,10312],
  .image [0,2,1,3,4,5,6,7,8,9,10,11,12,13,14,15] [10276,10308],
  .image [1,0,2,3,4,5,6,7,8,9,10,11,12,13,14,15] [10274,10306],
  .enter 32790,
  .bundle [32793,40969,33801,32913,32920] 32793 ⟨135,[17,17,17,17,34,23,23,17,34,17,40,34,26,43,43,49],1,117,[]⟩,
  .enter 17540,
  .pay ⟨112,[0,0,21,0,18,8,8,21,20,18,47,20,21,39,23,49],24,88,[]⟩,
  .image [0,2,1,3,4,5,6,7,8,9,10,11,12,13,14,15] [17540],
  .pay ⟨29,[0,4,4,0,6,3,3,3,7,4,9,9,5,7,7,14],6,24,[33033]⟩,
  .image [1,0,2,3,4,5,6,7,8,9,10,11,12,13,14,15] [32790],
  .image [0,1,3,2,4,5,6,7,8,9,10,11,12,13,14,15] [32789,32790],
  .image [0,2,1,3,4,5,6,7,8,9,10,11,12,13,14,15] [32789,32794],
  .enter 4896,
  .pay ⟨78,[0,0,0,0,11,13,9,3,24,13,20,24,16,23,24,36],18,60,[]⟩,
  .image [0,1,2,3,4,6,5,7,8,9,10,11,12,13,14,15] [4896],
  .enter 17540,
  .pay ⟨112,[0,0,21,0,18,8,8,21,20,18,47,20,21,39,23,49],24,88,[]⟩,
  .image [0,2,1,3,4,5,6,7,8,9,10,11,12,13,14,15] [17540],
  .image [1,0,2,3,4,5,6,7,8,9,10,11,12,13,14,15] [17538],
  .image [0,1,3,2,4,5,6,7,8,9,10,11,12,13,14,15] [17540],
  .enter 17600,
  .pay ⟨45,[0,0,0,0,7,0,10,10,8,7,17,8,10,17,11,18],10,35,[]⟩,
  .image [0,1,2,3,4,6,5,7,8,9,10,11,12,13,14,15] [17600],
  .pay ⟨608,[0,0,0,0,71,48,48,69,140,69,188,138,138,209,138,324],213,464,[]⟩
]
noncomputable def out0 : List Frame := []
theorem check0 : run base page0 [initial] = some out0 := by decide +kernel

noncomputable def pages : List (List Op) := [page0]
theorem certified : Certified base pages :=
  ⟨by decide +kernel, .more check0 (.nil)⟩
end Heavy.AllLow.R_658
namespace Heavy.AllLow.R_659
set_option maxHeartbeats 6000000
set_option maxRecDepth 16384
noncomputable def base : List Nat := [9504,10816,14464,35584,52224,61440]

noncomputable def page0 : List Op := [
  .pay ⟨63,[0,0,0,0,0,7,6,13,10,9,20,22,19,26,19,22],15,48,[]⟩
]
noncomputable def out0 : List Frame := []
theorem check0 : run base page0 [initial] = some out0 := by decide +kernel

noncomputable def pages : List (List Op) := [page0]
theorem certified : Certified base pages :=
  ⟨by decide +kernel, .more check0 (.nil)⟩
end Heavy.AllLow.R_659
namespace Heavy.AllLow.R_660
set_option maxHeartbeats 6000000
set_option maxRecDepth 16384
noncomputable def base : List Nat := [9504,10880,41152,49920,52224,61440]

noncomputable def page0 : List Op := [
  .pay ⟨60,[0,0,0,0,0,12,1,12,12,12,12,12,22,24,23,23],13,47,[]⟩
]
noncomputable def out0 : List Frame := []
theorem check0 : run base page0 [initial] = some out0 := by decide +kernel

noncomputable def pages : List (List Op) := [page0]
theorem certified : Certified base pages :=
  ⟨by decide +kernel, .more check0 (.nil)⟩
end Heavy.AllLow.R_660
namespace Heavy.AllLow.R_661
set_option maxHeartbeats 6000000
set_option maxRecDepth 16384
noncomputable def base : List Nat := [9504,14464,25152,35584,52224,61440]

noncomputable def page0 : List Op := [
  .pay ⟨152,[0,0,0,0,0,18,6,43,24,30,43,49,43,67,49,49],36,116,[]⟩
]
noncomputable def out0 : List Frame := []
theorem check0 : run base page0 [initial] = some out0 := by decide +kernel

noncomputable def pages : List (List Op) := [page0]
theorem certified : Certified base pages :=
  ⟨by decide +kernel, .more check0 (.nil)⟩
end Heavy.AllLow.R_661
namespace Heavy.AllLow.R_662
set_option maxHeartbeats 6000000
set_option maxRecDepth 16384
noncomputable def base : List Nat := [9504,16832,33216,50688,59392,61440]

noncomputable def page0 : List Op := [
  .pay ⟨170,[0,0,0,0,0,14,57,57,71,21,35,6,30,50,57,57],42,128,[]⟩
]
noncomputable def out0 : List Frame := []
theorem check0 : run base page0 [initial] = some out0 := by decide +kernel

noncomputable def pages : List (List Op) := [page0]
theorem certified : Certified base pages :=
  ⟨by decide +kernel, .more check0 (.nil)⟩
end Heavy.AllLow.R_662
namespace Heavy.AllLow.R_663
set_option maxHeartbeats 6000000
set_option maxRecDepth 16384
noncomputable def base : List Nat := [9504,18048,36352,41152,51456,61440]

noncomputable def page0 : List Op := [
  .pay ⟨28,[0,0,0,0,0,3,3,8,8,8,11,8,3,6,8,11],6,22,[]⟩
]
noncomputable def out0 : List Frame := []
theorem check0 : run base page0 [initial] = some out0 := by decide +kernel

noncomputable def pages : List (List Op) := [page0]
theorem certified : Certified base pages :=
  ⟨by decide +kernel, .more check0 (.nil)⟩
end Heavy.AllLow.R_663
