module

public import Lemma040.Route

@[expose] public section

namespace Heavy.AllLow.R_513
set_option maxHeartbeats 6000000
set_option maxRecDepth 16384
noncomputable def base : List Nat := [7424,33184,33216,50688,59392,61440]

noncomputable def page0 : List Op := [
  .pay ⟨129,[0,0,0,0,0,7,7,14,54,0,40,40,40,40,40,54],35,94,[]⟩
]
noncomputable def out0 : List Frame := []
theorem check0 : run base page0 [initial] = some out0 := by decide +kernel

noncomputable def pages : List (List Op) := [page0]
theorem certified : Certified base pages :=
  ⟨by decide +kernel, .more check0 (.nil)⟩
end Heavy.AllLow.R_513
namespace Heavy.AllLow.R_514
set_option maxHeartbeats 6000000
set_option maxRecDepth 16384
noncomputable def base : List Nat := [7424,35008,36352,36912,57600,61440]

noncomputable def page0 : List Op := [
  .pay ⟨79,[0,0,0,0,7,7,7,7,22,0,22,29,29,22,22,36],21,58,[]⟩
]
noncomputable def out0 : List Frame := []
theorem check0 : run base page0 [initial] = some out0 := by decide +kernel

noncomputable def pages : List (List Op) := [page0]
theorem certified : Certified base pages :=
  ⟨by decide +kernel, .more check0 (.nil)⟩
end Heavy.AllLow.R_514
namespace Heavy.AllLow.R_515
set_option maxHeartbeats 6000000
set_option maxRecDepth 16384
noncomputable def base : List Nat := [7680,8864,17216,34176,59392,61440]

noncomputable def page0 : List Op := [
  .pay ⟨26,[0,0,0,0,0,2,2,4,4,11,9,7,7,9,9,9],6,20,[]⟩
]
noncomputable def out0 : List Frame := []
theorem check0 : run base page0 [initial] = some out0 := by decide +kernel

noncomputable def pages : List (List Op) := [page0]
theorem certified : Certified base pages :=
  ⟨by decide +kernel, .more check0 (.nil)⟩
end Heavy.AllLow.R_515
namespace Heavy.AllLow.R_516
set_option maxHeartbeats 6000000
set_option maxRecDepth 16384
noncomputable def base : List Nat := [7680,8864,17600,34560,59392,61440]

noncomputable def page0 : List Op := [
  .pay ⟨83,[0,0,0,0,0,7,7,14,0,31,31,24,24,31,31,24],21,62,[]⟩
]
noncomputable def out0 : List Frame := []
theorem check0 : run base page0 [initial] = some out0 := by decide +kernel

noncomputable def pages : List (List Op) := [page0]
theorem certified : Certified base pages :=
  ⟨by decide +kernel, .more check0 (.nil)⟩
end Heavy.AllLow.R_516
namespace Heavy.AllLow.R_517
set_option maxHeartbeats 6000000
set_option maxRecDepth 16384
noncomputable def base : List Nat := [7680,9088,21632,36096,59392,61440]

noncomputable def page0 : List Op := [
  .pay ⟨39,[0,0,0,0,0,0,0,10,10,10,10,10,10,20,10,10],9,30,[]⟩
]
noncomputable def out0 : List Frame := []
theorem check0 : run base page0 [initial] = some out0 := by decide +kernel

noncomputable def pages : List (List Op) := [page0]
theorem certified : Certified base pages :=
  ⟨by decide +kernel, .more check0 (.nil)⟩
end Heavy.AllLow.R_517
namespace Heavy.AllLow.R_518
set_option maxHeartbeats 6000000
set_option maxRecDepth 16384
noncomputable def base : List Nat := [7680,9240,17504,34176,59392,61440]

noncomputable def page0 : List Op := [
  .pay ⟨20,[0,0,0,2,2,2,2,2,2,5,9,5,5,7,7,7],4,16,[]⟩
]
noncomputable def out0 : List Frame := []
theorem check0 : run base page0 [initial] = some out0 := by decide +kernel

noncomputable def pages : List (List Op) := [page0]
theorem certified : Certified base pages :=
  ⟨by decide +kernel, .more check0 (.nil)⟩
end Heavy.AllLow.R_518
namespace Heavy.AllLow.R_519
set_option maxHeartbeats 6000000
set_option maxRecDepth 16384
noncomputable def base : List Nat := [7680,9264,17600,34560,59392,61440]

noncomputable def page0 : List Op := [
  .pay ⟨83,[0,0,0,0,7,7,7,7,0,24,38,24,24,31,31,24],21,62,[]⟩
]
noncomputable def out0 : List Frame := []
theorem check0 : run base page0 [initial] = some out0 := by decide +kernel

noncomputable def pages : List (List Op) := [page0]
theorem certified : Certified base pages :=
  ⟨by decide +kernel, .more check0 (.nil)⟩
end Heavy.AllLow.R_519
namespace Heavy.AllLow.R_520
set_option maxHeartbeats 6000000
set_option maxRecDepth 16384
noncomputable def base : List Nat := [7680,9312,21632,36096,59392,61440]

noncomputable def page0 : List Op := [
  .pay ⟨86,[0,0,0,0,0,8,8,0,0,27,35,27,27,35,27,27],24,62,[]⟩
]
noncomputable def out0 : List Frame := []
theorem check0 : run base page0 [initial] = some out0 := by decide +kernel

noncomputable def pages : List (List Op) := [page0]
theorem certified : Certified base pages :=
  ⟨by decide +kernel, .more check0 (.nil)⟩
end Heavy.AllLow.R_520
namespace Heavy.AllLow.R_521
set_option maxHeartbeats 6000000
set_option maxRecDepth 16384
noncomputable def base : List Nat := [7680,9376,17600,34560,59392,61440]

noncomputable def page0 : List Op := [
  .pay ⟨86,[0,0,0,0,0,7,7,14,7,29,36,22,22,29,29,29],21,65,[]⟩
]
noncomputable def out0 : List Frame := []
theorem check0 : run base page0 [initial] = some out0 := by decide +kernel

noncomputable def pages : List (List Op) := [page0]
theorem certified : Certified base pages :=
  ⟨by decide +kernel, .more check0 (.nil)⟩
end Heavy.AllLow.R_521
namespace Heavy.AllLow.R_522
set_option maxHeartbeats 6000000
set_option maxRecDepth 16384
noncomputable def base : List Nat := [7680,9408,20864,34560,59392,61440]

noncomputable def page0 : List Op := [
  .pay ⟨174,[0,0,0,0,0,0,21,28,28,38,59,38,45,66,73,66],42,132,[]⟩
]
noncomputable def out0 : List Frame := []
theorem check0 : run base page0 [initial] = some out0 := by decide +kernel

noncomputable def pages : List (List Op) := [page0]
theorem certified : Certified base pages :=
  ⟨by decide +kernel, .more check0 (.nil)⟩
end Heavy.AllLow.R_522
namespace Heavy.AllLow.R_523
set_option maxHeartbeats 6000000
set_option maxRecDepth 16384
noncomputable def base : List Nat := [7680,9536,37248,43520,52224,61440]

noncomputable def page0 : List Op := [
  .pay ⟨8,[0,0,0,0,0,0,1,1,2,2,3,3,2,2,2,3],2,6,[]⟩
]
noncomputable def out0 : List Frame := []
theorem check0 : run base page0 [initial] = some out0 := by decide +kernel

noncomputable def pages : List (List Op) := [page0]
theorem certified : Certified base pages :=
  ⟨by decide +kernel, .more check0 (.nil)⟩
end Heavy.AllLow.R_523
namespace Heavy.AllLow.R_524
set_option maxHeartbeats 6000000
set_option maxRecDepth 16384
noncomputable def base : List Nat := [7680,12608,18816,34560,59392,61440]

noncomputable def page0 : List Op := [
  .pay ⟨18,[0,0,0,0,0,0,5,5,5,5,5,5,5,5,5,5],3,15,[]⟩
]
noncomputable def out0 : List Frame := []
theorem check0 : run base page0 [initial] = some out0 := by decide +kernel

noncomputable def pages : List (List Op) := [page0]
theorem certified : Certified base pages :=
  ⟨by decide +kernel, .more check0 (.nil)⟩
end Heavy.AllLow.R_524
namespace Heavy.AllLow.R_525
set_option maxHeartbeats 6000000
set_option maxRecDepth 16384
noncomputable def base : List Nat := [7680,16944,17600,34560,59392,61440]

noncomputable def page0 : List Op := [
  .pay ⟨83,[0,0,0,0,7,7,7,7,0,31,31,24,24,24,38,24],21,62,[]⟩
]
noncomputable def out0 : List Frame := []
theorem check0 : run base page0 [initial] = some out0 := by decide +kernel

noncomputable def pages : List (List Op) := [page0]
theorem certified : Certified base pages :=
  ⟨by decide +kernel, .more check0 (.nil)⟩
end Heavy.AllLow.R_525
namespace Heavy.AllLow.R_526
set_option maxHeartbeats 6000000
set_option maxRecDepth 16384
noncomputable def base : List Nat := [7680,16992,33664,58368,59392,61440]

noncomputable def page0 : List Op := [
  .pay ⟨64,[0,0,0,0,0,6,6,6,6,25,13,13,13,21,27,27],18,46,[]⟩
]
noncomputable def out0 : List Frame := []
theorem check0 : run base page0 [initial] = some out0 := by decide +kernel

noncomputable def pages : List (List Op) := [page0]
theorem certified : Certified base pages :=
  ⟨by decide +kernel, .more check0 (.nil)⟩
end Heavy.AllLow.R_526
namespace Heavy.AllLow.R_527
set_option maxHeartbeats 6000000
set_option maxRecDepth 16384
noncomputable def base : List Nat := [7680,17056,17600,34560,59392,61440]

noncomputable def page0 : List Op := [
  .pay ⟨86,[0,0,0,0,0,7,7,14,7,29,29,22,22,29,36,29],21,65,[]⟩
]
noncomputable def out0 : List Frame := []
theorem check0 : run base page0 [initial] = some out0 := by decide +kernel

noncomputable def pages : List (List Op) := [page0]
theorem certified : Certified base pages :=
  ⟨by decide +kernel, .more check0 (.nil)⟩
end Heavy.AllLow.R_527
namespace Heavy.AllLow.R_528
set_option maxHeartbeats 6000000
set_option maxRecDepth 16384
noncomputable def base : List Nat := [7680,17216,17456,34176,59392,61440]

noncomputable def page0 : List Op := [
  .pay ⟨26,[0,0,0,0,2,2,2,2,4,9,11,7,7,7,11,9],6,20,[]⟩
]
noncomputable def out0 : List Frame := []
theorem check0 : run base page0 [initial] = some out0 := by decide +kernel

noncomputable def pages : List (List Op) := [page0]
theorem certified : Certified base pages :=
  ⟨by decide +kernel, .more check0 (.nil)⟩
end Heavy.AllLow.R_528
namespace Heavy.AllLow.R_529
set_option maxHeartbeats 6000000
set_option maxRecDepth 16384
noncomputable def base : List Nat := [7680,17216,21632,36096,59392,61440]

noncomputable def page0 : List Op := [
  .pay ⟨86,[0,0,0,0,0,0,8,0,8,35,27,27,27,27,35,27],24,62,[]⟩
]
noncomputable def out0 : List Frame := []
theorem check0 : run base page0 [initial] = some out0 := by decide +kernel

noncomputable def pages : List (List Op) := [page0]
theorem certified : Certified base pages :=
  ⟨by decide +kernel, .more check0 (.nil)⟩
end Heavy.AllLow.R_529
namespace Heavy.AllLow.R_530
set_option maxHeartbeats 6000000
set_option maxRecDepth 16384
noncomputable def base : List Nat := [7680,17216,36096,37504,59392,61440]

noncomputable def page0 : List Op := [
  .pay ⟨78,[0,0,0,0,0,0,10,11,11,29,19,19,29,18,28,29],20,58,[]⟩
]
noncomputable def out0 : List Frame := []
theorem check0 : run base page0 [initial] = some out0 := by decide +kernel

noncomputable def pages : List (List Op) := [page0]
theorem certified : Certified base pages :=
  ⟨by decide +kernel, .more check0 (.nil)⟩
end Heavy.AllLow.R_530
namespace Heavy.AllLow.R_531
set_option maxHeartbeats 6000000
set_option maxRecDepth 16384
noncomputable def base : List Nat := [7680,17456,17600,34560,59392,61440]

noncomputable def page0 : List Op := [
  .pay ⟨106,[0,0,0,0,7,7,7,7,0,32,46,32,32,32,46,32],28,78,[]⟩
]
noncomputable def out0 : List Frame := []
theorem check0 : run base page0 [initial] = some out0 := by decide +kernel

noncomputable def pages : List (List Op) := [page0]
theorem certified : Certified base pages :=
  ⟨by decide +kernel, .more check0 (.nil)⟩
end Heavy.AllLow.R_531
namespace Heavy.AllLow.R_532
set_option maxHeartbeats 6000000
set_option maxRecDepth 16384
noncomputable def base : List Nat := [7680,17504,20864,34560,59392,61440]

noncomputable def page0 : List Op := [
  .pay ⟨199,[0,0,0,0,0,17,17,17,18,49,66,48,65,65,99,66],51,148,[]⟩
]
noncomputable def out0 : List Frame := []
theorem check0 : run base page0 [initial] = some out0 := by decide +kernel

noncomputable def pages : List (List Op) := [page0]
theorem certified : Certified base pages :=
  ⟨by decide +kernel, .more check0 (.nil)⟩
end Heavy.AllLow.R_532
namespace Heavy.AllLow.R_533
set_option maxHeartbeats 6000000
set_option maxRecDepth 16384
noncomputable def base : List Nat := [7680,17568,34560,37056,59392,61440]

noncomputable def page0 : List Op := [
  .pay ⟨81,[0,0,0,0,0,7,7,14,0,23,30,23,30,23,30,30],21,60,[]⟩
]
noncomputable def out0 : List Frame := []
theorem check0 : run base page0 [initial] = some out0 := by decide +kernel

noncomputable def pages : List (List Op) := [page0]
theorem certified : Certified base pages :=
  ⟨by decide +kernel, .more check0 (.nil)⟩
end Heavy.AllLow.R_533
namespace Heavy.AllLow.R_534
set_option maxHeartbeats 6000000
set_option maxRecDepth 16384
noncomputable def base : List Nat := [7680,17600,21248,36096,59392,61440]

noncomputable def page0 : List Op := [
  .pay ⟨62,[0,0,0,0,0,0,8,8,9,15,23,23,15,14,23,23],16,46,[]⟩
]
noncomputable def out0 : List Frame := []
theorem check0 : run base page0 [initial] = some out0 := by decide +kernel

noncomputable def pages : List (List Op) := [page0]
theorem certified : Certified base pages :=
  ⟨by decide +kernel, .more check0 (.nil)⟩
end Heavy.AllLow.R_534
namespace Heavy.AllLow.R_535
set_option maxHeartbeats 6000000
set_option maxRecDepth 16384
noncomputable def base : List Nat := [7680,18816,34560,37056,59392,61440]

noncomputable def page0 : List Op := [
  .pay ⟨210,[0,0,0,0,0,0,34,34,26,50,50,75,58,75,75,84],51,159,[]⟩
]
noncomputable def out0 : List Frame := []
theorem check0 : run base page0 [initial] = some out0 := by decide +kernel

noncomputable def pages : List (List Op) := [page0]
theorem certified : Certified base pages :=
  ⟨by decide +kernel, .more check0 (.nil)⟩
end Heavy.AllLow.R_535
namespace Heavy.AllLow.R_536
set_option maxHeartbeats 6000000
set_option maxRecDepth 16384
noncomputable def base : List Nat := [7680,34560,35008,36912,59392,61440]

noncomputable def page0 : List Op := [
  .pay ⟨79,[0,0,0,0,7,7,7,7,0,22,22,29,29,22,22,36],21,58,[]⟩
]
noncomputable def out0 : List Frame := []
theorem check0 : run base page0 [initial] = some out0 := by decide +kernel

noncomputable def pages : List (List Op) := [page0]
theorem certified : Certified base pages :=
  ⟨by decide +kernel, .more check0 (.nil)⟩
end Heavy.AllLow.R_536
