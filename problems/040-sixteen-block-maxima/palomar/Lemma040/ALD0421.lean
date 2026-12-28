module

public import Lemma040.Route

@[expose] public section

namespace Heavy.AllLow.R_421
set_option maxHeartbeats 6000000
set_option maxRecDepth 16384
noncomputable def base : List Nat := [6784,32992,37632,44032,52224,61440]

noncomputable def page0 : List Op := [
  .pay ⟨224,[0,0,0,0,0,30,30,40,30,40,47,57,87,47,47,124],60,164,[]⟩
]
noncomputable def out0 : List Frame := []
theorem check0 : run base page0 [initial] = some out0 := by decide +kernel

noncomputable def pages : List (List Op) := [page0]
theorem certified : Certified base pages :=
  ⟨by decide +kernel, .more check0 (.nil)⟩
end Heavy.AllLow.R_421
namespace Heavy.AllLow.R_422
set_option maxHeartbeats 6000000
set_option maxRecDepth 16384
noncomputable def base : List Nat := [6784,33984,34560,36912,59392,61440]

noncomputable def page0 : List Op := [
  .pay ⟨146,[0,0,0,0,12,12,9,49,9,49,18,40,52,40,40,70],36,110,[]⟩
]
noncomputable def out0 : List Frame := []
theorem check0 : run base page0 [initial] = some out0 := by decide +kernel

noncomputable def pages : List (List Op) := [page0]
theorem certified : Certified base pages :=
  ⟨by decide +kernel, .more check0 (.nil)⟩
end Heavy.AllLow.R_422
namespace Heavy.AllLow.R_423
set_option maxHeartbeats 6000000
set_option maxRecDepth 16384
noncomputable def base : List Nat := [6912,7424,33216,50688,59392,61440]

noncomputable def page0 : List Op := [
  .pay ⟨79,[0,0,0,0,0,0,7,7,25,18,18,18,18,15,33,40],21,58,[]⟩
]
noncomputable def out0 : List Frame := []
theorem check0 : run base page0 [initial] = some out0 := by decide +kernel

noncomputable def pages : List (List Op) := [page0]
theorem certified : Certified base pages :=
  ⟨by decide +kernel, .more check0 (.nil)⟩
end Heavy.AllLow.R_423
namespace Heavy.AllLow.R_424
set_option maxHeartbeats 6000000
set_option maxRecDepth 16384
noncomputable def base : List Nat := [6912,8896,27648,36352,49536,61440]

noncomputable def page0 : List Op := [
  .pay ⟨170,[0,0,0,0,0,0,14,35,21,71,57,57,36,50,57,57],42,128,[]⟩
]
noncomputable def out0 : List Frame := []
theorem check0 : run base page0 [initial] = some out0 := by decide +kernel

noncomputable def pages : List (List Op) := [page0]
theorem certified : Certified base pages :=
  ⟨by decide +kernel, .more check0 (.nil)⟩
end Heavy.AllLow.R_424
namespace Heavy.AllLow.R_425
set_option maxHeartbeats 6000000
set_option maxRecDepth 16384
noncomputable def base : List Nat := [6912,9088,27648,36352,49536,61440]

noncomputable def page0 : List Op := [
  .pay ⟨39,[0,0,0,0,0,0,0,10,10,10,10,10,10,10,20,10],9,30,[]⟩
]
noncomputable def out0 : List Frame := []
theorem check0 : run base page0 [initial] = some out0 := by decide +kernel

noncomputable def pages : List (List Op) := [page0]
theorem certified : Certified base pages :=
  ⟨by decide +kernel, .more check0 (.nil)⟩
end Heavy.AllLow.R_425
namespace Heavy.AllLow.R_426
set_option maxHeartbeats 6000000
set_option maxRecDepth 16384
noncomputable def base : List Nat := [6912,9536,9600,50688,59392,61440]

noncomputable def page0 : List Op := [
  .pay ⟨129,[0,0,0,0,0,0,7,7,54,40,14,40,40,54,40,40],35,94,[]⟩
]
noncomputable def out0 : List Frame := []
theorem check0 : run base page0 [initial] = some out0 := by decide +kernel

noncomputable def pages : List (List Op) := [page0]
theorem certified : Certified base pages :=
  ⟨by decide +kernel, .more check0 (.nil)⟩
end Heavy.AllLow.R_426
namespace Heavy.AllLow.R_427
set_option maxHeartbeats 6000000
set_option maxRecDepth 16384
noncomputable def base : List Nat := [6912,9600,33216,50688,59392,61440]

noncomputable def page0 : List Op := [
  .pay ⟨8,[0,0,0,0,0,0,1,1,3,2,1,2,2,3,3,3],2,6,[]⟩
]
noncomputable def out0 : List Frame := []
theorem check0 : run base page0 [initial] = some out0 := by decide +kernel

noncomputable def pages : List (List Op) := [page0]
theorem certified : Certified base pages :=
  ⟨by decide +kernel, .more check0 (.nil)⟩
end Heavy.AllLow.R_427
namespace Heavy.AllLow.R_428
set_option maxHeartbeats 6000000
set_option maxRecDepth 16384
noncomputable def base : List Nat := [6912,9856,33216,54272,59392,61440]

noncomputable def page0 : List Op := [
  .pay ⟨164,[0,0,0,0,0,0,14,35,47,54,21,33,54,54,54,68],42,122,[]⟩
]
noncomputable def out0 : List Frame := []
theorem check0 : run base page0 [initial] = some out0 := by decide +kernel

noncomputable def pages : List (List Op) := [page0]
theorem certified : Certified base pages :=
  ⟨by decide +kernel, .more check0 (.nil)⟩
end Heavy.AllLow.R_428
namespace Heavy.AllLow.R_429
set_option maxHeartbeats 6000000
set_option maxRecDepth 16384
noncomputable def base : List Nat := [6912,9856,33376,54272,59392,61440]

noncomputable def page0 : List Op := [
  .pay ⟨164,[0,0,0,0,0,14,14,21,33,68,21,33,54,54,54,68],42,122,[]⟩
]
noncomputable def out0 : List Frame := []
theorem check0 : run base page0 [initial] = some out0 := by decide +kernel

noncomputable def pages : List (List Op) := [page0]
theorem certified : Certified base pages :=
  ⟨by decide +kernel, .more check0 (.nil)⟩
end Heavy.AllLow.R_429
namespace Heavy.AllLow.R_430
set_option maxHeartbeats 6000000
set_option maxRecDepth 16384
noncomputable def base : List Nat := [6912,11392,37056,41728,52224,61440]

noncomputable def page0 : List Op := [
  .pay ⟨55,[0,0,0,0,0,0,4,17,13,13,13,26,17,13,13,17],12,43,[]⟩
]
noncomputable def out0 : List Frame := []
theorem check0 : run base page0 [initial] = some out0 := by decide +kernel

noncomputable def pages : List (List Op) := [page0]
theorem certified : Certified base pages :=
  ⟨by decide +kernel, .more check0 (.nil)⟩
end Heavy.AllLow.R_430
namespace Heavy.AllLow.R_431
set_option maxHeartbeats 6000000
set_option maxRecDepth 16384
noncomputable def base : List Nat := [6912,13376,18048,41728,52224,61440]

noncomputable def page0 : List Op := [
  .pay ⟨18,[0,0,0,0,0,0,5,5,5,5,5,5,5,5,5,5],3,15,[]⟩
]
noncomputable def out0 : List Frame := []
theorem check0 : run base page0 [initial] = some out0 := by decide +kernel

noncomputable def pages : List (List Op) := [page0]
theorem certified : Certified base pages :=
  ⟨by decide +kernel, .more check0 (.nil)⟩
end Heavy.AllLow.R_431
namespace Heavy.AllLow.R_432
set_option maxHeartbeats 6000000
set_option maxRecDepth 16384
noncomputable def base : List Nat := [6912,13440,35008,41728,52224,61440]

noncomputable def page0 : List Op := [
  .pay ⟨131,[0,0,0,0,0,0,1,32,17,17,31,49,48,48,48,49],34,97,[]⟩
]
noncomputable def out0 : List Frame := []
theorem check0 : run base page0 [initial] = some out0 := by decide +kernel

noncomputable def pages : List (List Op) := [page0]
theorem certified : Certified base pages :=
  ⟨by decide +kernel, .more check0 (.nil)⟩
end Heavy.AllLow.R_432
namespace Heavy.AllLow.R_433
set_option maxHeartbeats 6000000
set_option maxRecDepth 16384
noncomputable def base : List Nat := [6912,16800,33472,54272,59392,61440]

noncomputable def page0 : List Op := [
  .pay ⟨83,[0,0,0,0,0,7,7,14,31,31,0,24,24,24,31,31],21,62,[]⟩
]
noncomputable def out0 : List Frame := []
theorem check0 : run base page0 [initial] = some out0 := by decide +kernel

noncomputable def pages : List (List Op) := [page0]
theorem certified : Certified base pages :=
  ⟨by decide +kernel, .more check0 (.nil)⟩
end Heavy.AllLow.R_433
namespace Heavy.AllLow.R_434
set_option maxHeartbeats 6000000
set_option maxRecDepth 16384
noncomputable def base : List Nat := [6912,16944,33472,54272,59392,61440]

noncomputable def page0 : List Op := [
  .pay ⟨83,[0,0,0,0,7,7,7,7,24,38,0,24,24,24,31,31],21,62,[]⟩
]
noncomputable def out0 : List Frame := []
theorem check0 : run base page0 [initial] = some out0 := by decide +kernel

noncomputable def pages : List (List Op) := [page0]
theorem certified : Certified base pages :=
  ⟨by decide +kernel, .more check0 (.nil)⟩
end Heavy.AllLow.R_434
namespace Heavy.AllLow.R_435
set_option maxHeartbeats 6000000
set_option maxRecDepth 16384
noncomputable def base : List Nat := [6912,16992,27648,36352,49536,61440]

noncomputable def page0 : List Op := [
  .pay ⟨18,[0,0,0,0,0,2,2,3,3,7,5,7,4,4,7,5],4,14,[]⟩
]
noncomputable def out0 : List Frame := []
theorem check0 : run base page0 [initial] = some out0 := by decide +kernel

noncomputable def pages : List (List Op) := [page0]
theorem certified : Certified base pages :=
  ⟨by decide +kernel, .more check0 (.nil)⟩
end Heavy.AllLow.R_435
namespace Heavy.AllLow.R_436
set_option maxHeartbeats 6000000
set_option maxRecDepth 16384
noncomputable def base : List Nat := [6912,17216,27648,36352,49536,61440]

noncomputable def page0 : List Op := [
  .pay ⟨113,[0,0,0,0,0,0,4,21,25,42,38,42,21,21,42,38],29,84,[]⟩
]
noncomputable def out0 : List Frame := []
theorem check0 : run base page0 [initial] = some out0 := by decide +kernel

noncomputable def pages : List (List Op) := [page0]
theorem certified : Certified base pages :=
  ⟨by decide +kernel, .more check0 (.nil)⟩
end Heavy.AllLow.R_436
namespace Heavy.AllLow.R_437
set_option maxHeartbeats 6000000
set_option maxRecDepth 16384
noncomputable def base : List Nat := [6912,18048,37056,41728,52224,61440]

noncomputable def page0 : List Op := [
  .pay ⟨166,[0,0,0,0,0,0,14,35,55,55,21,34,48,55,55,69],42,124,[]⟩
]
noncomputable def out0 : List Frame := []
theorem check0 : run base page0 [initial] = some out0 := by decide +kernel

noncomputable def pages : List (List Op) := [page0]
theorem certified : Certified base pages :=
  ⟨by decide +kernel, .more check0 (.nil)⟩
end Heavy.AllLow.R_437
namespace Heavy.AllLow.R_438
set_option maxHeartbeats 6000000
set_option maxRecDepth 16384
noncomputable def base : List Nat := [6912,25344,33472,44032,52224,61440]

noncomputable def page0 : List Op := [
  .pay ⟨79,[0,0,0,0,0,0,7,7,18,25,15,33,18,18,18,40],21,58,[]⟩
]
noncomputable def out0 : List Frame := []
theorem check0 : run base page0 [initial] = some out0 := by decide +kernel

noncomputable def pages : List (List Op) := [page0]
theorem certified : Certified base pages :=
  ⟨by decide +kernel, .more check0 (.nil)⟩
end Heavy.AllLow.R_438
namespace Heavy.AllLow.R_439
set_option maxHeartbeats 6000000
set_option maxRecDepth 16384
noncomputable def base : List Nat := [6912,33072,33472,54272,59392,61440]

noncomputable def page0 : List Op := [
  .pay ⟨83,[0,0,0,0,7,7,7,7,31,31,0,24,24,24,24,38],21,62,[]⟩
]
noncomputable def out0 : List Frame := []
theorem check0 : run base page0 [initial] = some out0 := by decide +kernel

noncomputable def pages : List (List Op) := [page0]
theorem certified : Certified base pages :=
  ⟨by decide +kernel, .more check0 (.nil)⟩
end Heavy.AllLow.R_439
namespace Heavy.AllLow.R_440
set_option maxHeartbeats 6000000
set_option maxRecDepth 16384
noncomputable def base : List Nat := [6912,35008,36912,41728,52224,61440]

noncomputable def page0 : List Op := [
  .pay ⟨79,[0,0,0,0,7,7,7,7,22,22,0,29,29,22,22,36],21,58,[]⟩
]
noncomputable def out0 : List Frame := []
theorem check0 : run base page0 [initial] = some out0 := by decide +kernel

noncomputable def pages : List (List Op) := [page0]
theorem certified : Certified base pages :=
  ⟨by decide +kernel, .more check0 (.nil)⟩
end Heavy.AllLow.R_440
namespace Heavy.AllLow.R_441
set_option maxHeartbeats 6000000
set_option maxRecDepth 16384
noncomputable def base : List Nat := [7176,33984,34560,36912,59392,61440]

noncomputable def page0 : List Op := [
  .pay ⟨146,[0,0,0,40,12,12,9,9,9,9,58,40,52,40,40,70],36,110,[]⟩
]
noncomputable def out0 : List Frame := []
theorem check0 : run base page0 [initial] = some out0 := by decide +kernel

noncomputable def pages : List (List Op) := [page0]
theorem certified : Certified base pages :=
  ⟨by decide +kernel, .more check0 (.nil)⟩
end Heavy.AllLow.R_441
namespace Heavy.AllLow.R_442
set_option maxHeartbeats 6000000
set_option maxRecDepth 16384
noncomputable def base : List Nat := [7184,9312,9600,50688,59392,61440]

noncomputable def page0 : List Op := [
  .pay ⟨110,[0,0,0,0,22,11,11,11,11,18,44,22,22,44,40,40],26,84,[]⟩
]
noncomputable def out0 : List Frame := []
theorem check0 : run base page0 [initial] = some out0 := by decide +kernel

noncomputable def pages : List (List Op) := [page0]
theorem certified : Certified base pages :=
  ⟨by decide +kernel, .more check0 (.nil)⟩
end Heavy.AllLow.R_442
namespace Heavy.AllLow.R_443
set_option maxHeartbeats 6000000
set_option maxRecDepth 16384
noncomputable def base : List Nat := [7184,10336,10624,45568,52224,61440]

noncomputable def page0 : List Op := [
  .pay ⟨106,[0,0,0,0,32,7,7,7,7,0,32,46,32,46,32,32],28,78,[]⟩
]
noncomputable def out0 : List Frame := []
theorem check0 : run base page0 [initial] = some out0 := by decide +kernel

noncomputable def pages : List (List Op) := [page0]
theorem certified : Certified base pages :=
  ⟨by decide +kernel, .more check0 (.nil)⟩
end Heavy.AllLow.R_443
namespace Heavy.AllLow.R_444
set_option maxHeartbeats 6000000
set_option maxRecDepth 16384
noncomputable def base : List Nat := [7200,9536,9600,50688,59392,61440]

noncomputable def page0 : List Op := [
  .pay ⟨85,[0,0,0,0,0,18,7,7,14,14,32,18,18,32,32,32],21,64,[]⟩
]
noncomputable def out0 : List Frame := []
theorem check0 : run base page0 [initial] = some out0 := by decide +kernel

noncomputable def pages : List (List Op) := [page0]
theorem certified : Certified base pages :=
  ⟨by decide +kernel, .more check0 (.nil)⟩
end Heavy.AllLow.R_444
namespace Heavy.AllLow.R_445
set_option maxHeartbeats 6000000
set_option maxRecDepth 16384
noncomputable def base : List Nat := [7200,9536,10624,45568,52224,61440]

noncomputable def page0 : List Op := [
  .pay ⟨99,[0,0,0,0,0,29,8,8,16,1,37,37,30,38,29,30],24,75,[]⟩
]
noncomputable def out0 : List Frame := []
theorem check0 : run base page0 [initial] = some out0 := by decide +kernel

noncomputable def pages : List (List Op) := [page0]
theorem certified : Certified base pages :=
  ⟨by decide +kernel, .more check0 (.nil)⟩
end Heavy.AllLow.R_445
namespace Heavy.AllLow.R_446
set_option maxHeartbeats 6000000
set_option maxRecDepth 16384
noncomputable def base : List Nat := [7200,10432,11008,41008,52224,61440]

noncomputable def page0 : List Op := [
  .pay ⟨106,[0,0,0,0,0,32,7,7,7,7,32,46,32,46,32,32],28,78,[]⟩
]
noncomputable def out0 : List Frame := []
theorem check0 : run base page0 [initial] = some out0 := by decide +kernel

noncomputable def pages : List (List Op) := [page0]
theorem certified : Certified base pages :=
  ⟨by decide +kernel, .more check0 (.nil)⟩
end Heavy.AllLow.R_446
namespace Heavy.AllLow.R_447
set_option maxHeartbeats 6000000
set_option maxRecDepth 16384
noncomputable def base : List Nat := [7200,17056,33984,34560,59392,61440]

noncomputable def page0 : List Op := [
  .pay ⟨50,[0,0,0,0,0,18,3,7,3,7,20,14,14,14,18,20],12,38,[]⟩
]
noncomputable def out0 : List Frame := []
theorem check0 : run base page0 [initial] = some out0 := by decide +kernel

noncomputable def pages : List (List Op) := [page0]
theorem certified : Certified base pages :=
  ⟨by decide +kernel, .more check0 (.nil)⟩
end Heavy.AllLow.R_447
namespace Heavy.AllLow.R_448
set_option maxHeartbeats 6000000
set_option maxRecDepth 16384
noncomputable def base : List Nat := [7200,17432,33984,34560,59392,61440]

noncomputable def page0 : List Op := [
  .pay ⟨50,[0,0,0,4,4,14,3,3,3,3,24,14,14,14,18,20],12,38,[]⟩
]
noncomputable def out0 : List Frame := []
theorem check0 : run base page0 [initial] = some out0 := by decide +kernel

noncomputable def pages : List (List Op) := [page0]
theorem certified : Certified base pages :=
  ⟨by decide +kernel, .more check0 (.nil)⟩
end Heavy.AllLow.R_448
namespace Heavy.AllLow.R_449
set_option maxHeartbeats 6000000
set_option maxRecDepth 16384
noncomputable def base : List Nat := [7200,18048,20800,34560,59392,61440]

noncomputable def page0 : List Op := [
  .pay ⟨83,[0,0,0,0,0,22,9,9,12,12,34,22,31,22,31,25],18,65,[]⟩
]
noncomputable def out0 : List Frame := []
theorem check0 : run base page0 [initial] = some out0 := by decide +kernel

noncomputable def pages : List (List Op) := [page0]
theorem certified : Certified base pages :=
  ⟨by decide +kernel, .more check0 (.nil)⟩
end Heavy.AllLow.R_449
namespace Heavy.AllLow.R_450
set_option maxHeartbeats 6000000
set_option maxRecDepth 16384
noncomputable def base : List Nat := [7200,21120,33984,34560,59392,61440]

noncomputable def page0 : List Op := [
  .pay ⟨25,[0,0,0,0,0,5,3,3,3,3,8,5,8,8,11,11],6,19,[]⟩
]
noncomputable def out0 : List Frame := []
theorem check0 : run base page0 [initial] = some out0 := by decide +kernel

noncomputable def pages : List (List Op) := [page0]
theorem certified : Certified base pages :=
  ⟨by decide +kernel, .more check0 (.nil)⟩
end Heavy.AllLow.R_450
namespace Heavy.AllLow.R_451
set_option maxHeartbeats 6000000
set_option maxRecDepth 16384
noncomputable def base : List Nat := [7200,32824,33984,34560,59392,61440]

noncomputable def page0 : List Op := [
  .pay ⟨50,[0,0,0,4,4,18,3,3,3,3,20,14,14,14,14,24],12,38,[]⟩
]
noncomputable def out0 : List Frame := []
theorem check0 : run base page0 [initial] = some out0 := by decide +kernel

noncomputable def pages : List (List Op) := [page0]
theorem certified : Certified base pages :=
  ⟨by decide +kernel, .more check0 (.nil)⟩
end Heavy.AllLow.R_451
namespace Heavy.AllLow.R_452
set_option maxHeartbeats 6000000
set_option maxRecDepth 16384
noncomputable def base : List Nat := [7232,8640,18048,34560,59392,61440]

noncomputable def page0 : List Op := [
  .pay ⟨13,[0,0,0,0,0,0,3,2,2,2,4,3,3,6,5,5],3,10,[]⟩
]
noncomputable def out0 : List Frame := []
theorem check0 : run base page0 [initial] = some out0 := by decide +kernel

noncomputable def pages : List (List Op) := [page0]
theorem certified : Certified base pages :=
  ⟨by decide +kernel, .more check0 (.nil)⟩
end Heavy.AllLow.R_452
namespace Heavy.AllLow.R_453
set_option maxHeartbeats 6000000
set_option maxRecDepth 16384
noncomputable def base : List Nat := [7232,8800,18048,34560,59392,61440]

noncomputable def page0 : List Op := [
  .pay ⟨50,[0,0,0,0,0,4,18,3,3,10,20,14,14,18,17,17],12,38,[]⟩
]
noncomputable def out0 : List Frame := []
theorem check0 : run base page0 [initial] = some out0 := by decide +kernel

noncomputable def pages : List (List Op) := [page0]
theorem certified : Certified base pages :=
  ⟨by decide +kernel, .more check0 (.nil)⟩
end Heavy.AllLow.R_453
namespace Heavy.AllLow.R_454
set_option maxHeartbeats 6000000
set_option maxRecDepth 16384
noncomputable def base : List Nat := [7232,9264,18048,34560,59392,61440]

noncomputable def page0 : List Op := [
  .pay ⟨41,[0,0,0,0,4,4,11,3,3,6,18,11,11,15,14,14],9,32,[]⟩
]
noncomputable def out0 : List Frame := []
theorem check0 : run base page0 [initial] = some out0 := by decide +kernel

noncomputable def pages : List (List Op) := [page0]
theorem certified : Certified base pages :=
  ⟨by decide +kernel, .more check0 (.nil)⟩
end Heavy.AllLow.R_454
namespace Heavy.AllLow.R_455
set_option maxHeartbeats 6000000
set_option maxRecDepth 16384
noncomputable def base : List Nat := [7232,9600,33216,50688,59392,61440]

noncomputable def page0 : List Op := [
  .pay ⟨257,[0,0,0,0,0,0,66,44,44,54,93,49,49,76,103,103],61,196,[]⟩
]
noncomputable def out0 : List Frame := []
theorem check0 : run base page0 [initial] = some out0 := by decide +kernel

noncomputable def pages : List (List Op) := [page0]
theorem certified : Certified base pages :=
  ⟨by decide +kernel, .more check0 (.nil)⟩
end Heavy.AllLow.R_455
namespace Heavy.AllLow.R_456
set_option maxHeartbeats 6000000
set_option maxRecDepth 16384
noncomputable def base : List Nat := [7232,9856,11008,37408,52224,61440]

noncomputable def page0 : List Op := [
  .pay ⟨26,[0,0,0,0,0,2,7,2,2,6,9,9,9,9,7,9],6,20,[]⟩
]
noncomputable def out0 : List Frame := []
theorem check0 : run base page0 [initial] = some out0 := by decide +kernel

noncomputable def pages : List (List Op) := [page0]
theorem certified : Certified base pages :=
  ⟨by decide +kernel, .more check0 (.nil)⟩
end Heavy.AllLow.R_456
namespace Heavy.AllLow.R_457
set_option maxHeartbeats 6000000
set_option maxRecDepth 16384
noncomputable def base : List Nat := [7232,9856,11008,41056,52224,61440]

noncomputable def page0 : List Op := [
  .pay ⟨211,[0,0,0,0,0,2,64,17,17,34,79,79,62,81,62,64],51,160,[]⟩
]
noncomputable def out0 : List Frame := []
theorem check0 : run base page0 [initial] = some out0 := by decide +kernel

noncomputable def pages : List (List Op) := [page0]
theorem certified : Certified base pages :=
  ⟨by decide +kernel, .more check0 (.nil)⟩
end Heavy.AllLow.R_457
namespace Heavy.AllLow.R_458
set_option maxHeartbeats 6000000
set_option maxRecDepth 16384
noncomputable def base : List Nat := [7232,10624,33216,45568,52224,61440]

noncomputable def page0 : List Op := [
  .pay ⟨44,[0,0,0,0,0,0,11,11,11,0,12,12,11,11,12,22],10,34,[]⟩
]
noncomputable def out0 : List Frame := []
theorem check0 : run base page0 [initial] = some out0 := by decide +kernel

noncomputable def pages : List (List Op) := [page0]
theorem certified : Certified base pages :=
  ⟨by decide +kernel, .more check0 (.nil)⟩
end Heavy.AllLow.R_458
namespace Heavy.AllLow.R_459
set_option maxHeartbeats 6000000
set_option maxRecDepth 16384
noncomputable def base : List Nat := [7232,10880,11008,37408,52224,61440]

noncomputable def page0 : List Op := [
  .pay ⟨178,[0,0,0,0,0,15,50,9,9,33,50,68,65,68,50,65],45,133,[]⟩
]
noncomputable def out0 : List Frame := []
theorem check0 : run base page0 [initial] = some out0 := by decide +kernel

noncomputable def pages : List (List Op) := [page0]
theorem certified : Certified base pages :=
  ⟨by decide +kernel, .more check0 (.nil)⟩
end Heavy.AllLow.R_459
namespace Heavy.AllLow.R_460
set_option maxHeartbeats 6000000
set_option maxRecDepth 16384
noncomputable def base : List Nat := [7232,10880,11008,41056,52224,61440]

noncomputable def page0 : List Op := [
  .pay ⟨129,[0,0,0,0,0,0,40,7,7,14,40,54,40,54,40,40],35,94,[]⟩
]
noncomputable def out0 : List Frame := []
theorem check0 : run base page0 [initial] = some out0 := by decide +kernel

noncomputable def pages : List (List Op) := [page0]
theorem certified : Certified base pages :=
  ⟨by decide +kernel, .more check0 (.nil)⟩
end Heavy.AllLow.R_460
namespace Heavy.AllLow.R_461
set_option maxHeartbeats 6000000
set_option maxRecDepth 16384
noncomputable def base : List Nat := [7232,12672,18048,34560,59392,61440]

noncomputable def page0 : List Op := [
  .pay ⟨154,[0,0,0,0,0,0,47,24,24,18,65,47,53,53,47,47],36,118,[]⟩
]
noncomputable def out0 : List Frame := []
theorem check0 : run base page0 [initial] = some out0 := by decide +kernel

noncomputable def pages : List (List Op) := [page0]
theorem certified : Certified base pages :=
  ⟨by decide +kernel, .more check0 (.nil)⟩
end Heavy.AllLow.R_461
namespace Heavy.AllLow.R_462
set_option maxHeartbeats 6000000
set_option maxRecDepth 16384
noncomputable def base : List Nat := [7232,16736,18048,34560,59392,61440]

noncomputable def page0 : List Op := [
  .pay ⟨172,[0,0,0,0,0,18,65,18,24,24,71,47,47,47,65,53],36,136,[]⟩
]
noncomputable def out0 : List Frame := []
theorem check0 : run base page0 [initial] = some out0 := by decide +kernel

noncomputable def pages : List (List Op) := [page0]
theorem certified : Certified base pages :=
  ⟨by decide +kernel, .more check0 (.nil)⟩
end Heavy.AllLow.R_462
namespace Heavy.AllLow.R_463
set_option maxHeartbeats 6000000
set_option maxRecDepth 16384
noncomputable def base : List Nat := [7232,16832,34432,34560,59392,61440]

noncomputable def page0 : List Op := [
  .pay ⟨26,[0,0,0,0,0,0,10,3,3,3,10,7,7,7,10,10],6,20,[]⟩
]
noncomputable def out0 : List Frame := []
theorem check0 : run base page0 [initial] = some out0 := by decide +kernel

noncomputable def pages : List (List Op) := [page0]
theorem certified : Certified base pages :=
  ⟨by decide +kernel, .more check0 (.nil)⟩
end Heavy.AllLow.R_463
namespace Heavy.AllLow.R_464
set_option maxHeartbeats 6000000
set_option maxRecDepth 16384
noncomputable def base : List Nat := [7232,16992,34432,34560,59392,61440]

noncomputable def page0 : List Op := [
  .pay ⟨122,[0,0,0,0,0,10,45,6,6,22,47,35,35,35,45,47],30,92,[]⟩
]
noncomputable def out0 : List Frame := []
theorem check0 : run base page0 [initial] = some out0 := by decide +kernel

noncomputable def pages : List (List Op) := [page0]
theorem certified : Certified base pages :=
  ⟨by decide +kernel, .more check0 (.nil)⟩
end Heavy.AllLow.R_464
namespace Heavy.AllLow.R_465
set_option maxHeartbeats 6000000
set_option maxRecDepth 16384
noncomputable def base : List Nat := [7232,17216,36352,37248,59392,61440]

noncomputable def page0 : List Op := [
  .pay ⟨150,[0,0,0,0,0,0,33,7,28,28,40,40,40,40,61,75],42,108,[]⟩
]
noncomputable def out0 : List Frame := []
theorem check0 : run base page0 [initial] = some out0 := by decide +kernel

noncomputable def pages : List (List Op) := [page0]
theorem certified : Certified base pages :=
  ⟨by decide +kernel, .more check0 (.nil)⟩
end Heavy.AllLow.R_465
namespace Heavy.AllLow.R_466
set_option maxHeartbeats 6000000
set_option maxRecDepth 16384
noncomputable def base : List Nat := [7232,17456,34432,34560,59392,61440]

noncomputable def page0 : List Op := [
  .pay ⟨122,[0,0,0,0,10,10,35,6,6,12,57,35,35,35,45,47],30,92,[]⟩
]
noncomputable def out0 : List Frame := []
theorem check0 : run base page0 [initial] = some out0 := by decide +kernel

noncomputable def pages : List (List Op) := [page0]
theorem certified : Certified base pages :=
  ⟨by decide +kernel, .more check0 (.nil)⟩
end Heavy.AllLow.R_466
