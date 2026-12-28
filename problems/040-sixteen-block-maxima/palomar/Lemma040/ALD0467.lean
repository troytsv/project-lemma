module

public import Lemma040.Route

@[expose] public section

namespace Heavy.AllLow.R_467
set_option maxHeartbeats 6000000
set_option maxRecDepth 16384
noncomputable def base : List Nat := [7232,17504,34432,34560,59392,61440]

noncomputable def page0 : List Op := [
  .pay ⟨129,[0,0,0,0,0,0,40,7,7,14,54,40,40,40,40,54],35,94,[]⟩
]
noncomputable def out0 : List Frame := []
theorem check0 : run base page0 [initial] = some out0 := by decide +kernel

noncomputable def pages : List (List Op) := [page0]
theorem certified : Certified base pages :=
  ⟨by decide +kernel, .more check0 (.nil)⟩
end Heavy.AllLow.R_467
namespace Heavy.AllLow.R_468
set_option maxHeartbeats 6000000
set_option maxRecDepth 16384
noncomputable def base : List Nat := [7232,17696,36352,37248,59392,61440]

noncomputable def page0 : List Op := [
  .pay ⟨81,[0,0,0,0,0,7,23,7,14,0,30,23,30,23,30,30],21,60,[]⟩
]
noncomputable def out0 : List Frame := []
theorem check0 : run base page0 [initial] = some out0 := by decide +kernel

noncomputable def pages : List (List Op) := [page0]
theorem certified : Certified base pages :=
  ⟨by decide +kernel, .more check0 (.nil)⟩
end Heavy.AllLow.R_468
namespace Heavy.AllLow.R_469
set_option maxHeartbeats 6000000
set_option maxRecDepth 16384
noncomputable def base : List Nat := [7232,17792,36352,37248,59392,61440]

noncomputable def page0 : List Op := [
  .pay ⟨90,[0,0,0,0,0,0,11,17,17,12,28,23,28,28,28,40],22,68,[]⟩
]
noncomputable def out0 : List Frame := []
theorem check0 : run base page0 [initial] = some out0 := by decide +kernel

noncomputable def pages : List (List Op) := [page0]
theorem certified : Certified base pages :=
  ⟨by decide +kernel, .more check0 (.nil)⟩
end Heavy.AllLow.R_469
namespace Heavy.AllLow.R_470
set_option maxHeartbeats 6000000
set_option maxRecDepth 16384
noncomputable def base : List Nat := [7232,21120,25856,35200,36352,61440]

noncomputable def page0 : List Op := [
  .pay ⟨55,[0,0,0,0,0,0,4,13,13,13,17,17,17,13,26,13],12,43,[]⟩
]
noncomputable def out0 : List Frame := []
theorem check0 : run base page0 [initial] = some out0 := by decide +kernel

noncomputable def pages : List (List Op) := [page0]
theorem certified : Certified base pages :=
  ⟨by decide +kernel, .more check0 (.nil)⟩
end Heavy.AllLow.R_470
namespace Heavy.AllLow.R_471
set_option maxHeartbeats 6000000
set_option maxRecDepth 16384
noncomputable def base : List Nat := [7232,26880,35200,36352,49248,61440]

noncomputable def page0 : List Op := [
  .pay ⟨134,[0,0,0,0,0,26,27,26,26,26,27,53,27,26,52,52],29,105,[]⟩
]
noncomputable def out0 : List Frame := []
theorem check0 : run base page0 [initial] = some out0 := by decide +kernel

noncomputable def pages : List (List Op) := [page0]
theorem certified : Certified base pages :=
  ⟨by decide +kernel, .more check0 (.nil)⟩
end Heavy.AllLow.R_471
namespace Heavy.AllLow.R_472
set_option maxHeartbeats 6000000
set_option maxRecDepth 16384
noncomputable def base : List Nat := [7232,32880,34432,34560,59392,61440]

noncomputable def page0 : List Op := [
  .pay ⟨122,[0,0,0,0,10,10,45,6,6,12,47,35,35,35,35,57],30,92,[]⟩
]
noncomputable def out0 : List Frame := []
theorem check0 : run base page0 [initial] = some out0 := by decide +kernel

noncomputable def pages : List (List Op) := [page0]
theorem certified : Certified base pages :=
  ⟨by decide +kernel, .more check0 (.nil)⟩
end Heavy.AllLow.R_472
namespace Heavy.AllLow.R_473
set_option maxHeartbeats 6000000
set_option maxRecDepth 16384
noncomputable def base : List Nat := [7232,32880,36352,37248,59392,61440]

noncomputable def page0 : List Op := [
  .pay ⟨81,[0,0,0,0,7,7,30,7,7,0,23,23,30,23,23,37],21,60,[]⟩
]
noncomputable def out0 : List Frame := []
theorem check0 : run base page0 [initial] = some out0 := by decide +kernel

noncomputable def pages : List (List Op) := [page0]
theorem certified : Certified base pages :=
  ⟨by decide +kernel, .more check0 (.nil)⟩
end Heavy.AllLow.R_473
namespace Heavy.AllLow.R_474
set_option maxHeartbeats 6000000
set_option maxRecDepth 16384
noncomputable def base : List Nat := [7296,7424,9088,50688,59392,61440]

noncomputable def page0 : List Op := [
  .pay ⟨39,[0,0,0,0,0,0,0,10,10,10,10,10,10,20,10,10],9,30,[]⟩
]
noncomputable def out0 : List Frame := []
theorem check0 : run base page0 [initial] = some out0 := by decide +kernel

noncomputable def pages : List (List Op) := [page0]
theorem certified : Certified base pages :=
  ⟨by decide +kernel, .more check0 (.nil)⟩
end Heavy.AllLow.R_474
namespace Heavy.AllLow.R_475
set_option maxHeartbeats 6000000
set_option maxRecDepth 16384
noncomputable def base : List Nat := [7296,7424,9312,50688,59392,61440]

noncomputable def page0 : List Op := [
  .pay ⟨8,[0,0,0,0,0,1,1,1,1,1,3,2,2,3,3,3],2,6,[]⟩
]
noncomputable def out0 : List Frame := []
theorem check0 : run base page0 [initial] = some out0 := by decide +kernel

noncomputable def pages : List (List Op) := [page0]
theorem certified : Certified base pages :=
  ⟨by decide +kernel, .more check0 (.nil)⟩
end Heavy.AllLow.R_475
namespace Heavy.AllLow.R_476
set_option maxHeartbeats 6000000
set_option maxRecDepth 16384
noncomputable def base : List Nat := [7296,7424,33216,50688,59392,61440]

noncomputable def page0 : List Op := [
  .pay ⟨39,[0,0,0,0,0,0,10,10,10,0,10,10,10,10,10,20],9,30,[]⟩
]
noncomputable def out0 : List Frame := []
theorem check0 : run base page0 [initial] = some out0 := by decide +kernel

noncomputable def pages : List (List Op) := [page0]
theorem certified : Certified base pages :=
  ⟨by decide +kernel, .more check0 (.nil)⟩
end Heavy.AllLow.R_476
namespace Heavy.AllLow.R_477
set_option maxHeartbeats 6000000
set_option maxRecDepth 16384
noncomputable def base : List Nat := [7296,9984,11008,37440,52224,61440]

noncomputable def page0 : List Op := [
  .pay ⟨11,[0,0,0,0,0,0,2,3,3,3,3,3,3,4,3,3],2,9,[]⟩
]
noncomputable def out0 : List Frame := []
theorem check0 : run base page0 [initial] = some out0 := by decide +kernel

noncomputable def pages : List (List Op) := [page0]
theorem certified : Certified base pages :=
  ⟨by decide +kernel, .more check0 (.nil)⟩
end Heavy.AllLow.R_477
namespace Heavy.AllLow.R_478
set_option maxHeartbeats 6000000
set_option maxRecDepth 16384
noncomputable def base : List Nat := [7296,9984,11008,41152,52224,61440]

noncomputable def page0 : List Op := [
  .pay ⟨39,[0,0,0,0,0,0,0,10,10,10,10,10,10,20,10,10],9,30,[]⟩
]
noncomputable def out0 : List Frame := []
theorem check0 : run base page0 [initial] = some out0 := by decide +kernel

noncomputable def pages : List (List Op) := [page0]
theorem certified : Certified base pages :=
  ⟨by decide +kernel, .more check0 (.nil)⟩
end Heavy.AllLow.R_478
namespace Heavy.AllLow.R_479
set_option maxHeartbeats 6000000
set_option maxRecDepth 16384
noncomputable def base : List Nat := [7296,11008,21056,33664,52224,61440]

noncomputable def page0 : List Op := [
  .pay ⟨20,[0,0,0,0,0,0,2,4,4,5,7,7,5,4,8,7],4,16,[]⟩
]
noncomputable def out0 : List Frame := []
theorem check0 : run base page0 [initial] = some out0 := by decide +kernel

noncomputable def pages : List (List Op) := [page0]
theorem certified : Certified base pages :=
  ⟨by decide +kernel, .more check0 (.nil)⟩
end Heavy.AllLow.R_479
namespace Heavy.AllLow.R_480
set_option maxHeartbeats 6000000
set_option maxRecDepth 16384
noncomputable def base : List Nat := [7296,11008,24768,33664,52224,61440]

noncomputable def page0 : List Op := [
  .pay ⟨102,[0,0,0,0,0,0,10,23,23,23,26,36,23,33,36,36],20,82,[]⟩
]
noncomputable def out0 : List Frame := []
theorem check0 : run base page0 [initial] = some out0 := by decide +kernel

noncomputable def pages : List (List Op) := [page0]
theorem certified : Certified base pages :=
  ⟨by decide +kernel, .more check0 (.nil)⟩
end Heavy.AllLow.R_480
namespace Heavy.AllLow.R_481
set_option maxHeartbeats 6000000
set_option maxRecDepth 16384
noncomputable def base : List Nat := [7424,7680,17216,33664,59392,61440]

noncomputable def page0 : List Op := [
  .pay ⟨19,[0,0,0,0,0,0,2,3,5,5,5,5,5,5,7,8],4,15,[]⟩
]
noncomputable def out0 : List Frame := []
theorem check0 : run base page0 [initial] = some out0 := by decide +kernel

noncomputable def pages : List (List Op) := [page0]
theorem certified : Certified base pages :=
  ⟨by decide +kernel, .more check0 (.nil)⟩
end Heavy.AllLow.R_481
namespace Heavy.AllLow.R_482
set_option maxHeartbeats 6000000
set_option maxRecDepth 16384
noncomputable def base : List Nat := [7424,7680,17280,33664,59392,61440]

noncomputable def page0 : List Op := [
  .pay ⟨18,[0,0,0,0,0,0,0,5,5,5,5,5,5,5,5,5],3,15,[]⟩
]
noncomputable def out0 : List Frame := []
theorem check0 : run base page0 [initial] = some out0 := by decide +kernel

noncomputable def pages : List (List Op) := [page0]
theorem certified : Certified base pages :=
  ⟨by decide +kernel, .more check0 (.nil)⟩
end Heavy.AllLow.R_482
namespace Heavy.AllLow.R_483
set_option maxHeartbeats 6000000
set_option maxRecDepth 16384
noncomputable def base : List Nat := [7424,7680,17456,33984,59392,61440]

noncomputable def page0 : List Op := [
  .pay ⟨83,[0,0,0,0,7,7,7,7,0,24,38,24,24,24,31,31],21,62,[]⟩
]
noncomputable def out0 : List Frame := []
theorem check0 : run base page0 [initial] = some out0 := by decide +kernel

noncomputable def pages : List (List Op) := [page0]
theorem certified : Certified base pages :=
  ⟨by decide +kernel, .more check0 (.nil)⟩
end Heavy.AllLow.R_483
namespace Heavy.AllLow.R_484
set_option maxHeartbeats 6000000
set_option maxRecDepth 16384
noncomputable def base : List Nat := [7424,7680,17568,33984,59392,61440]

noncomputable def page0 : List Op := [
  .pay ⟨106,[0,0,0,0,0,7,7,14,0,32,46,32,32,32,39,39],28,78,[]⟩
]
noncomputable def out0 : List Frame := []
theorem check0 : run base page0 [initial] = some out0 := by decide +kernel

noncomputable def pages : List (List Op) := [page0]
theorem certified : Certified base pages :=
  ⟨by decide +kernel, .more check0 (.nil)⟩
end Heavy.AllLow.R_484
namespace Heavy.AllLow.R_485
set_option maxHeartbeats 6000000
set_option maxRecDepth 16384
noncomputable def base : List Nat := [7424,7680,17600,33664,59392,61440]

noncomputable def page0 : List Op := [
  .pay ⟨113,[0,0,0,0,0,0,8,35,27,27,35,27,27,27,35,54],24,89,[]⟩
]
noncomputable def out0 : List Frame := []
theorem check0 : run base page0 [initial] = some out0 := by decide +kernel

noncomputable def pages : List (List Op) := [page0]
theorem certified : Certified base pages :=
  ⟨by decide +kernel, .more check0 (.nil)⟩
end Heavy.AllLow.R_485
namespace Heavy.AllLow.R_486
set_option maxHeartbeats 6000000
set_option maxRecDepth 16384
noncomputable def base : List Nat := [7424,7680,33600,33664,59392,61440]

noncomputable def page0 : List Op := [
  .pay ⟨39,[0,0,0,0,0,0,0,10,10,10,10,10,10,10,10,20],9,30,[]⟩
]
noncomputable def out0 : List Frame := []
theorem check0 : run base page0 [initial] = some out0 := by decide +kernel

noncomputable def pages : List (List Op) := [page0]
theorem certified : Certified base pages :=
  ⟨by decide +kernel, .more check0 (.nil)⟩
end Heavy.AllLow.R_486
namespace Heavy.AllLow.R_487
set_option maxHeartbeats 6000000
set_option maxRecDepth 16384
noncomputable def base : List Nat := [7424,7680,33664,33888,59392,61440]

noncomputable def page0 : List Op := [
  .pay ⟨113,[0,0,0,0,0,8,8,27,27,27,35,27,27,27,27,62],24,89,[]⟩
]
noncomputable def out0 : List Frame := []
theorem check0 : run base page0 [initial] = some out0 := by decide +kernel

noncomputable def pages : List (List Op) := [page0]
theorem certified : Certified base pages :=
  ⟨by decide +kernel, .more check0 (.nil)⟩
end Heavy.AllLow.R_487
namespace Heavy.AllLow.R_488
set_option maxHeartbeats 6000000
set_option maxRecDepth 16384
noncomputable def base : List Nat := [7424,7680,33664,33984,59392,61440]

noncomputable def page0 : List Op := [
  .pay ⟨39,[0,0,0,0,0,0,0,10,10,10,10,10,10,10,10,20],9,30,[]⟩
]
noncomputable def out0 : List Frame := []
theorem check0 : run base page0 [initial] = some out0 := by decide +kernel

noncomputable def pages : List (List Op) := [page0]
theorem certified : Certified base pages :=
  ⟨by decide +kernel, .more check0 (.nil)⟩
end Heavy.AllLow.R_488
namespace Heavy.AllLow.R_489
set_option maxHeartbeats 6000000
set_option maxRecDepth 16384
noncomputable def base : List Nat := [7424,7680,33840,33984,59392,61440]

noncomputable def page0 : List Op := [
  .pay ⟨106,[0,0,0,0,7,7,7,7,0,32,46,32,32,32,32,46],28,78,[]⟩
]
noncomputable def out0 : List Frame := []
theorem check0 : run base page0 [initial] = some out0 := by decide +kernel

noncomputable def pages : List (List Op) := [page0]
theorem certified : Certified base pages :=
  ⟨by decide +kernel, .more check0 (.nil)⟩
end Heavy.AllLow.R_489
namespace Heavy.AllLow.R_490
set_option maxHeartbeats 6000000
set_option maxRecDepth 16384
noncomputable def base : List Nat := [7424,7680,33952,33984,59392,61440]

noncomputable def page0 : List Op := [
  .pay ⟨129,[0,0,0,0,0,7,7,14,0,40,54,40,40,40,40,54],35,94,[]⟩
]
noncomputable def out0 : List Frame := []
theorem check0 : run base page0 [initial] = some out0 := by decide +kernel

noncomputable def pages : List (List Op) := [page0]
theorem certified : Certified base pages :=
  ⟨by decide +kernel, .more check0 (.nil)⟩
end Heavy.AllLow.R_490
namespace Heavy.AllLow.R_491
set_option maxHeartbeats 6000000
set_option maxRecDepth 16384
noncomputable def base : List Nat := [7424,9088,9312,50688,59392,61440]

noncomputable def page0 : List Op := [
  .pay ⟨64,[0,0,0,0,0,7,7,7,25,7,25,18,18,25,18,18],14,50,[]⟩
]
noncomputable def out0 : List Frame := []
theorem check0 : run base page0 [initial] = some out0 := by decide +kernel

noncomputable def pages : List (List Op) := [page0]
theorem certified : Certified base pages :=
  ⟨by decide +kernel, .more check0 (.nil)⟩
end Heavy.AllLow.R_491
namespace Heavy.AllLow.R_492
set_option maxHeartbeats 6000000
set_option maxRecDepth 16384
noncomputable def base : List Nat := [7424,9088,33120,50688,59392,61440]

noncomputable def page0 : List Op := [
  .pay ⟨83,[0,0,0,0,0,7,7,7,38,7,24,24,24,31,24,31],21,62,[]⟩
]
noncomputable def out0 : List Frame := []
theorem check0 : run base page0 [initial] = some out0 := by decide +kernel

noncomputable def pages : List (List Op) := [page0]
theorem certified : Certified base pages :=
  ⟨by decide +kernel, .more check0 (.nil)⟩
end Heavy.AllLow.R_492
namespace Heavy.AllLow.R_493
set_option maxHeartbeats 6000000
set_option maxRecDepth 16384
noncomputable def base : List Nat := [7424,9312,24960,43520,52224,61440]

noncomputable def page0 : List Op := [
  .pay ⟨110,[0,0,0,0,0,11,11,0,33,3,44,36,33,44,33,36],30,80,[]⟩
]
noncomputable def out0 : List Frame := []
theorem check0 : run base page0 [initial] = some out0 := by decide +kernel

noncomputable def pages : List (List Op) := [page0]
theorem certified : Certified base pages :=
  ⟨by decide +kernel, .more check0 (.nil)⟩
end Heavy.AllLow.R_493
namespace Heavy.AllLow.R_494
set_option maxHeartbeats 6000000
set_option maxRecDepth 16384
noncomputable def base : List Nat := [7424,9376,37056,43520,52224,61440]

noncomputable def page0 : List Op := [
  .pay ⟨172,[0,0,0,0,0,21,14,35,37,21,58,58,51,58,37,72],42,130,[]⟩
]
noncomputable def out0 : List Frame := []
theorem check0 : run base page0 [initial] = some out0 := by decide +kernel

noncomputable def pages : List (List Op) := [page0]
theorem certified : Certified base pages :=
  ⟨by decide +kernel, .more check0 (.nil)⟩
end Heavy.AllLow.R_494
namespace Heavy.AllLow.R_495
set_option maxHeartbeats 6000000
set_option maxRecDepth 16384
noncomputable def base : List Nat := [7424,9408,33184,50688,59392,61440]

noncomputable def page0 : List Op := [
  .pay ⟨176,[0,0,0,0,0,14,21,35,53,21,60,39,39,60,60,74],42,134,[]⟩
]
noncomputable def out0 : List Frame := []
theorem check0 : run base page0 [initial] = some out0 := by decide +kernel

noncomputable def pages : List (List Op) := [page0]
theorem certified : Certified base pages :=
  ⟨by decide +kernel, .more check0 (.nil)⟩
end Heavy.AllLow.R_495
namespace Heavy.AllLow.R_496
set_option maxHeartbeats 6000000
set_option maxRecDepth 16384
noncomputable def base : List Nat := [7424,9600,33120,50688,59392,61440]

noncomputable def page0 : List Op := [
  .pay ⟨86,[0,0,0,0,0,8,8,0,35,0,27,27,27,27,27,35],24,62,[]⟩
]
noncomputable def out0 : List Frame := []
theorem check0 : run base page0 [initial] = some out0 := by decide +kernel

noncomputable def pages : List (List Op) := [page0]
theorem certified : Certified base pages :=
  ⟨by decide +kernel, .more check0 (.nil)⟩
end Heavy.AllLow.R_496
namespace Heavy.AllLow.R_497
set_option maxHeartbeats 6000000
set_option maxRecDepth 16384
noncomputable def base : List Nat := [7424,9792,21120,43520,52224,61440]

noncomputable def page0 : List Op := [
  .pay ⟨13,[0,0,0,0,0,0,2,2,2,4,4,4,4,4,4,4],3,10,[]⟩
]
noncomputable def out0 : List Frame := []
theorem check0 : run base page0 [initial] = some out0 := by decide +kernel

noncomputable def pages : List (List Op) := [page0]
theorem certified : Certified base pages :=
  ⟨by decide +kernel, .more check0 (.nil)⟩
end Heavy.AllLow.R_497
namespace Heavy.AllLow.R_498
set_option maxHeartbeats 6000000
set_option maxRecDepth 16384
noncomputable def base : List Nat := [7424,10336,24960,43520,52224,61440]

noncomputable def page0 : List Op := [
  .pay ⟨42,[0,0,0,0,0,4,4,0,13,0,13,17,13,17,13,13],12,30,[]⟩
]
noncomputable def out0 : List Frame := []
theorem check0 : run base page0 [initial] = some out0 := by decide +kernel

noncomputable def pages : List (List Op) := [page0]
theorem certified : Certified base pages :=
  ⟨by decide +kernel, .more check0 (.nil)⟩
end Heavy.AllLow.R_498
namespace Heavy.AllLow.R_499
set_option maxHeartbeats 6000000
set_option maxRecDepth 16384
noncomputable def base : List Nat := [7424,10400,37056,43520,52224,61440]

noncomputable def page0 : List Op := [
  .pay ⟨79,[0,0,0,0,0,7,7,14,22,0,22,29,29,29,22,29],21,58,[]⟩
]
noncomputable def out0 : List Frame := []
theorem check0 : run base page0 [initial] = some out0 := by decide +kernel

noncomputable def pages : List (List Op) := [page0]
theorem certified : Certified base pages :=
  ⟨by decide +kernel, .more check0 (.nil)⟩
end Heavy.AllLow.R_499
namespace Heavy.AllLow.R_500
set_option maxHeartbeats 6000000
set_option maxRecDepth 16384
noncomputable def base : List Nat := [7424,12864,19072,36352,57600,61440]

noncomputable def page0 : List Op := [
  .pay ⟨80,[0,0,0,0,0,0,7,7,19,14,19,26,26,33,33,26],21,59,[]⟩
]
noncomputable def out0 : List Frame := []
theorem check0 : run base page0 [initial] = some out0 := by decide +kernel

noncomputable def pages : List (List Op) := [page0]
theorem certified : Certified base pages :=
  ⟨by decide +kernel, .more check0 (.nil)⟩
end Heavy.AllLow.R_500
namespace Heavy.AllLow.R_501
set_option maxHeartbeats 6000000
set_option maxRecDepth 16384
noncomputable def base : List Nat := [7424,16688,33216,50688,59392,61440]

noncomputable def page0 : List Op := [
  .pay ⟨275,[0,0,0,0,31,31,31,31,95,27,60,60,60,87,118,118],66,209,[]⟩
]
noncomputable def out0 : List Frame := []
theorem check0 : run base page0 [initial] = some out0 := by decide +kernel

noncomputable def pages : List (List Op) := [page0]
theorem certified : Certified base pages :=
  ⟨by decide +kernel, .more check0 (.nil)⟩
end Heavy.AllLow.R_501
namespace Heavy.AllLow.R_502
set_option maxHeartbeats 6000000
set_option maxRecDepth 16384
noncomputable def base : List Nat := [7424,16800,33216,50688,59392,61440]

noncomputable def page0 : List Op := [
  .pay ⟨82,[0,0,0,0,0,7,7,14,27,7,20,20,20,27,34,34],21,61,[]⟩
]
noncomputable def out0 : List Frame := []
theorem check0 : run base page0 [initial] = some out0 := by decide +kernel

noncomputable def pages : List (List Op) := [page0]
theorem certified : Certified base pages :=
  ⟨by decide +kernel, .more check0 (.nil)⟩
end Heavy.AllLow.R_502
namespace Heavy.AllLow.R_503
set_option maxHeartbeats 6000000
set_option maxRecDepth 16384
noncomputable def base : List Nat := [7424,16832,33216,50688,59392,61440]

noncomputable def page0 : List Op := [
  .pay ⟨110,[0,0,0,0,0,0,31,31,53,11,33,22,22,22,33,33],24,86,[]⟩
]
noncomputable def out0 : List Frame := []
theorem check0 : run base page0 [initial] = some out0 := by decide +kernel

noncomputable def pages : List (List Op) := [page0]
theorem certified : Certified base pages :=
  ⟨by decide +kernel, .more check0 (.nil)⟩
end Heavy.AllLow.R_503
namespace Heavy.AllLow.R_504
set_option maxHeartbeats 6000000
set_option maxRecDepth 16384
noncomputable def base : List Nat := [7424,17280,37056,43520,52224,61440]

noncomputable def page0 : List Op := [
  .pay ⟨140,[0,0,0,0,0,0,5,33,28,28,46,46,28,23,51,74],38,102,[]⟩
]
noncomputable def out0 : List Frame := []
theorem check0 : run base page0 [initial] = some out0 := by decide +kernel

noncomputable def pages : List (List Op) := [page0]
theorem certified : Certified base pages :=
  ⟨by decide +kernel, .more check0 (.nil)⟩
end Heavy.AllLow.R_504
namespace Heavy.AllLow.R_505
set_option maxHeartbeats 6000000
set_option maxRecDepth 16384
noncomputable def base : List Nat := [7424,19072,36352,37056,57600,61440]

noncomputable def page0 : List Op := [
  .pay ⟨13,[0,0,0,0,0,0,2,2,3,3,5,5,4,3,3,5],3,10,[]⟩
]
noncomputable def out0 : List Frame := []
theorem check0 : run base page0 [initial] = some out0 := by decide +kernel

noncomputable def pages : List (List Op) := [page0]
theorem certified : Certified base pages :=
  ⟨by decide +kernel, .more check0 (.nil)⟩
end Heavy.AllLow.R_505
namespace Heavy.AllLow.R_506
set_option maxHeartbeats 6000000
set_option maxRecDepth 16384
noncomputable def base : List Nat := [7424,21120,33216,43520,52224,61440]

noncomputable def page0 : List Op := [
  .pay ⟨58,[0,0,0,0,0,0,7,14,15,7,15,15,22,15,22,22],14,44,[]⟩
]
noncomputable def out0 : List Frame := []
theorem check0 : run base page0 [initial] = some out0 := by decide +kernel

noncomputable def pages : List (List Op) := [page0]
theorem certified : Certified base pages :=
  ⟨by decide +kernel, .more check0 (.nil)⟩
end Heavy.AllLow.R_506
namespace Heavy.AllLow.R_507
set_option maxHeartbeats 6000000
set_option maxRecDepth 16384
noncomputable def base : List Nat := [7424,21120,33600,43520,52224,61440]

noncomputable def page0 : List Op := [
  .pay ⟨33,[0,0,0,0,0,0,5,4,6,9,7,10,10,9,10,15],8,25,[]⟩
]
noncomputable def out0 : List Frame := []
theorem check0 : run base page0 [initial] = some out0 := by decide +kernel

noncomputable def pages : List (List Op) := [page0]
theorem certified : Certified base pages :=
  ⟨by decide +kernel, .more check0 (.nil)⟩
end Heavy.AllLow.R_507
namespace Heavy.AllLow.R_508
set_option maxHeartbeats 6000000
set_option maxRecDepth 16384
noncomputable def base : List Nat := [7424,21120,35008,36352,57600,61440]

noncomputable def page0 : List Op := [
  .pay ⟨240,[0,0,0,0,0,0,21,35,43,35,64,85,78,78,92,99],63,177,[]⟩
]
noncomputable def out0 : List Frame := []
theorem check0 : run base page0 [initial] = some out0 := by decide +kernel

noncomputable def pages : List (List Op) := [page0]
theorem certified : Certified base pages :=
  ⟨by decide +kernel, .more check0 (.nil)⟩
end Heavy.AllLow.R_508
namespace Heavy.AllLow.R_509
set_option maxHeartbeats 6000000
set_option maxRecDepth 16384
noncomputable def base : List Nat := [7424,24960,33120,43520,52224,61440]

noncomputable def page0 : List Op := [
  .pay ⟨8,[0,0,0,0,0,1,1,1,3,0,2,2,2,3,3,3],2,6,[]⟩
]
noncomputable def out0 : List Frame := []
theorem check0 : run base page0 [initial] = some out0 := by decide +kernel

noncomputable def pages : List (List Op) := [page0]
theorem certified : Certified base pages :=
  ⟨by decide +kernel, .more check0 (.nil)⟩
end Heavy.AllLow.R_509
namespace Heavy.AllLow.R_510
set_option maxHeartbeats 6000000
set_option maxRecDepth 16384
noncomputable def base : List Nat := [7424,24960,33600,43520,52224,61440]

noncomputable def page0 : List Op := [
  .pay ⟨143,[0,0,0,0,0,0,32,11,44,32,33,33,33,44,44,65],34,109,[]⟩
]
noncomputable def out0 : List Frame := []
theorem check0 : run base page0 [initial] = some out0 := by decide +kernel

noncomputable def pages : List (List Op) := [page0]
theorem certified : Certified base pages :=
  ⟨by decide +kernel, .more check0 (.nil)⟩
end Heavy.AllLow.R_510
namespace Heavy.AllLow.R_511
set_option maxHeartbeats 6000000
set_option maxRecDepth 16384
noncomputable def base : List Nat := [7424,33072,33216,50688,59392,61440]

noncomputable def page0 : List Op := [
  .pay ⟨106,[0,0,0,0,7,7,7,7,46,0,32,32,32,32,32,46],28,78,[]⟩
]
noncomputable def out0 : List Frame := []
theorem check0 : run base page0 [initial] = some out0 := by decide +kernel

noncomputable def pages : List (List Op) := [page0]
theorem certified : Certified base pages :=
  ⟨by decide +kernel, .more check0 (.nil)⟩
end Heavy.AllLow.R_511
namespace Heavy.AllLow.R_512
set_option maxHeartbeats 6000000
set_option maxRecDepth 16384
noncomputable def base : List Nat := [7424,33072,37056,43520,52224,61440]

noncomputable def page0 : List Op := [
  .pay ⟨20,[0,0,0,0,2,2,2,2,7,0,6,6,7,5,6,9],5,15,[]⟩
]
noncomputable def out0 : List Frame := []
theorem check0 : run base page0 [initial] = some out0 := by decide +kernel

noncomputable def pages : List (List Op) := [page0]
theorem certified : Certified base pages :=
  ⟨by decide +kernel, .more check0 (.nil)⟩
end Heavy.AllLow.R_512
