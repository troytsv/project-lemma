module

public import Lemma040.Route

@[expose] public section

namespace Heavy.AllLow.R_346
set_option maxHeartbeats 6000000
set_option maxRecDepth 16384
noncomputable def base : List Nat := [6528,9536,32992,43520,52224,61440]

noncomputable def page0 : List Op := [
  .pay ⟨83,[0,0,0,0,0,10,15,16,21,11,21,27,21,26,21,42],20,63,[]⟩
]
noncomputable def out0 : List Frame := []
theorem check0 : run base page0 [initial] = some out0 := by decide +kernel

noncomputable def pages : List (List Op) := [page0]
theorem certified : Certified base pages :=
  ⟨by decide +kernel, .more check0 (.nil)⟩
end Heavy.AllLow.R_346
namespace Heavy.AllLow.R_347
set_option maxHeartbeats 6000000
set_option maxRecDepth 16384
noncomputable def base : List Nat := [6528,9536,33072,43520,52224,61440]

noncomputable def page0 : List Op := [
  .pay ⟨113,[0,0,0,0,12,12,17,18,35,33,23,39,21,38,21,54],24,89,[]⟩
]
noncomputable def out0 : List Frame := []
theorem check0 : run base page0 [initial] = some out0 := by decide +kernel

noncomputable def pages : List (List Op) := [page0]
theorem certified : Certified base pages :=
  ⟨by decide +kernel, .more check0 (.nil)⟩
end Heavy.AllLow.R_347
namespace Heavy.AllLow.R_348
set_option maxHeartbeats 6000000
set_option maxRecDepth 16384
noncomputable def base : List Nat := [6528,9536,38400,43520,52224,61440]

noncomputable def page0 : List Op := [
  .pay ⟨52,[0,0,0,0,0,0,6,14,20,10,13,17,17,13,10,20],12,40,[]⟩
]
noncomputable def out0 : List Frame := []
theorem check0 : run base page0 [initial] = some out0 := by decide +kernel

noncomputable def pages : List (List Op) := [page0]
theorem certified : Certified base pages :=
  ⟨by decide +kernel, .more check0 (.nil)⟩
end Heavy.AllLow.R_348
namespace Heavy.AllLow.R_349
set_option maxHeartbeats 6000000
set_option maxRecDepth 16384
noncomputable def base : List Nat := [6528,9600,17216,43520,52224,61440]

noncomputable def page0 : List Op := [
  .pay ⟨236,[0,0,0,0,0,0,23,45,68,89,45,78,45,78,56,111],57,179,[]⟩
]
noncomputable def out0 : List Frame := []
theorem check0 : run base page0 [initial] = some out0 := by decide +kernel

noncomputable def pages : List (List Op) := [page0]
theorem certified : Certified base pages :=
  ⟨by decide +kernel, .more check0 (.nil)⟩
end Heavy.AllLow.R_349
namespace Heavy.AllLow.R_350
set_option maxHeartbeats 6000000
set_option maxRecDepth 16384
noncomputable def base : List Nat := [6528,9600,17280,43520,52224,61440]

noncomputable def page0 : List Op := [
  .pay ⟨39,[0,0,0,0,0,0,0,10,10,10,10,10,10,10,10,20],9,30,[]⟩
]
noncomputable def out0 : List Frame := []
theorem check0 : run base page0 [initial] = some out0 := by decide +kernel

noncomputable def pages : List (List Op) := [page0]
theorem certified : Certified base pages :=
  ⟨by decide +kernel, .more check0 (.nil)⟩
end Heavy.AllLow.R_350
namespace Heavy.AllLow.R_351
set_option maxHeartbeats 6000000
set_option maxRecDepth 16384
noncomputable def base : List Nat := [6528,9600,22016,36352,59392,61440]

noncomputable def page0 : List Op := [
  .pay ⟨18,[0,0,0,0,0,0,0,5,5,5,5,5,5,5,5,5],3,15,[]⟩
]
noncomputable def out0 : List Frame := []
theorem check0 : run base page0 [initial] = some out0 := by decide +kernel

noncomputable def pages : List (List Op) := [page0]
theorem certified : Certified base pages :=
  ⟨by decide +kernel, .more check0 (.nil)⟩
end Heavy.AllLow.R_351
namespace Heavy.AllLow.R_352
set_option maxHeartbeats 6000000
set_option maxRecDepth 16384
noncomputable def base : List Nat := [6528,9600,33120,43520,52224,61440]

noncomputable def page0 : List Op := [
  .pay ⟨134,[0,0,0,0,0,11,11,27,38,42,24,45,24,45,21,74],33,101,[]⟩
]
noncomputable def out0 : List Frame := []
theorem check0 : run base page0 [initial] = some out0 := by decide +kernel

noncomputable def pages : List (List Op) := [page0]
theorem certified : Certified base pages :=
  ⟨by decide +kernel, .more check0 (.nil)⟩
end Heavy.AllLow.R_352
namespace Heavy.AllLow.R_353
set_option maxHeartbeats 6000000
set_option maxRecDepth 16384
noncomputable def base : List Nat := [6528,9856,21760,36352,59392,61440]

noncomputable def page0 : List Op := [
  .pay ⟨18,[0,0,0,0,0,0,0,5,5,5,5,5,5,5,5,5],3,15,[]⟩
]
noncomputable def out0 : List Frame := []
theorem check0 : run base page0 [initial] = some out0 := by decide +kernel

noncomputable def pages : List (List Op) := [page0]
theorem certified : Certified base pages :=
  ⟨by decide +kernel, .more check0 (.nil)⟩
end Heavy.AllLow.R_353
namespace Heavy.AllLow.R_354
set_option maxHeartbeats 6000000
set_option maxRecDepth 16384
noncomputable def base : List Nat := [6528,10336,41344,51712,52224,61440]

noncomputable def page0 : List Op := [
  .pay ⟨62,[0,0,0,0,0,8,8,15,15,0,8,23,15,23,23,23],16,46,[]⟩
]
noncomputable def out0 : List Frame := []
theorem check0 : run base page0 [initial] = some out0 := by decide +kernel

noncomputable def pages : List (List Op) := [page0]
theorem certified : Certified base pages :=
  ⟨by decide +kernel, .more check0 (.nil)⟩
end Heavy.AllLow.R_354
namespace Heavy.AllLow.R_355
set_option maxHeartbeats 6000000
set_option maxRecDepth 16384
noncomputable def base : List Nat := [6528,11776,41152,49920,52224,61440]

noncomputable def page0 : List Op := [
  .pay ⟨27,[0,0,0,0,0,0,2,7,5,5,9,10,5,7,9,11],6,21,[]⟩
]
noncomputable def out0 : List Frame := []
theorem check0 : run base page0 [initial] = some out0 := by decide +kernel

noncomputable def pages : List (List Op) := [page0]
theorem certified : Certified base pages :=
  ⟨by decide +kernel, .more check0 (.nil)⟩
end Heavy.AllLow.R_355
namespace Heavy.AllLow.R_356
set_option maxHeartbeats 6000000
set_option maxRecDepth 16384
noncomputable def base : List Nat := [6528,13376,18048,34560,59392,61440]

noncomputable def page0 : List Op := [
  .pay ⟨18,[0,0,0,0,0,0,5,5,5,5,5,5,5,5,5,5],3,15,[]⟩
]
noncomputable def out0 : List Frame := []
theorem check0 : run base page0 [initial] = some out0 := by decide +kernel

noncomputable def pages : List (List Op) := [page0]
theorem certified : Certified base pages :=
  ⟨by decide +kernel, .more check0 (.nil)⟩
end Heavy.AllLow.R_356
namespace Heavy.AllLow.R_357
set_option maxHeartbeats 6000000
set_option maxRecDepth 16384
noncomputable def base : List Nat := [6528,13568,17216,43520,52224,61440]

noncomputable def page0 : List Op := [
  .pay ⟨68,[0,0,0,0,0,0,9,1,26,9,16,16,25,25,24,24],18,50,[]⟩
]
noncomputable def out0 : List Frame := []
theorem check0 : run base page0 [initial] = some out0 := by decide +kernel

noncomputable def pages : List (List Op) := [page0]
theorem certified : Certified base pages :=
  ⟨by decide +kernel, .more check0 (.nil)⟩
end Heavy.AllLow.R_357
namespace Heavy.AllLow.R_358
set_option maxHeartbeats 6000000
set_option maxRecDepth 16384
noncomputable def base : List Nat := [6528,13568,33120,43520,52224,61440]

noncomputable def page0 : List Op := [
  .pay ⟨86,[0,0,0,0,0,8,8,0,35,0,27,27,27,27,27,35],24,62,[]⟩
]
noncomputable def out0 : List Frame := []
theorem check0 : run base page0 [initial] = some out0 := by decide +kernel

noncomputable def pages : List (List Op) := [page0]
theorem certified : Certified base pages :=
  ⟨by decide +kernel, .more check0 (.nil)⟩
end Heavy.AllLow.R_358
namespace Heavy.AllLow.R_359
set_option maxHeartbeats 6000000
set_option maxRecDepth 16384
noncomputable def base : List Nat := [6528,16736,18048,34560,59392,61440]

noncomputable def page0 : List Op := [
  .pay ⟨88,[0,0,0,0,0,12,12,29,35,12,12,23,23,23,35,29],18,70,[]⟩
]
noncomputable def out0 : List Frame := []
theorem check0 : run base page0 [initial] = some out0 := by decide +kernel

noncomputable def pages : List (List Op) := [page0]
theorem certified : Certified base pages :=
  ⟨by decide +kernel, .more check0 (.nil)⟩
end Heavy.AllLow.R_359
namespace Heavy.AllLow.R_360
set_option maxHeartbeats 6000000
set_option maxRecDepth 16384
noncomputable def base : List Nat := [6528,16736,41344,51712,52224,61440]

noncomputable def page0 : List Op := [
  .pay ⟨86,[0,0,0,0,0,8,8,27,35,0,0,27,27,27,35,27],24,62,[]⟩
]
noncomputable def out0 : List Frame := []
theorem check0 : run base page0 [initial] = some out0 := by decide +kernel

noncomputable def pages : List (List Op) := [page0]
theorem certified : Certified base pages :=
  ⟨by decide +kernel, .more check0 (.nil)⟩
end Heavy.AllLow.R_360
namespace Heavy.AllLow.R_361
set_option maxHeartbeats 6000000
set_option maxRecDepth 16384
noncomputable def base : List Nat := [6528,17056,17728,38400,59392,61440]

noncomputable def page0 : List Op := [
  .pay ⟨80,[0,0,0,0,0,9,9,25,25,12,12,16,28,25,34,28],18,62,[]⟩
]
noncomputable def out0 : List Frame := []
theorem check0 : run base page0 [initial] = some out0 := by decide +kernel

noncomputable def pages : List (List Op) := [page0]
theorem certified : Certified base pages :=
  ⟨by decide +kernel, .more check0 (.nil)⟩
end Heavy.AllLow.R_361
namespace Heavy.AllLow.R_362
set_option maxHeartbeats 6000000
set_option maxRecDepth 16384
noncomputable def base : List Nat := [6528,17728,32992,38400,59392,61440]

noncomputable def page0 : List Op := [
  .pay ⟨38,[0,0,0,0,0,3,6,13,13,3,6,10,13,10,13,16],9,29,[]⟩
]
noncomputable def out0 : List Frame := []
theorem check0 : run base page0 [initial] = some out0 := by decide +kernel

noncomputable def pages : List (List Op) := [page0]
theorem certified : Certified base pages :=
  ⟨by decide +kernel, .more check0 (.nil)⟩
end Heavy.AllLow.R_362
namespace Heavy.AllLow.R_363
set_option maxHeartbeats 6000000
set_option maxRecDepth 16384
noncomputable def base : List Nat := [6528,17728,33072,38400,59392,61440]

noncomputable def page0 : List Op := [
  .pay ⟨28,[0,0,0,0,3,3,4,6,10,3,4,6,9,9,10,12],6,22,[]⟩
]
noncomputable def out0 : List Frame := []
theorem check0 : run base page0 [initial] = some out0 := by decide +kernel

noncomputable def pages : List (List Op) := [page0]
theorem certified : Certified base pages :=
  ⟨by decide +kernel, .more check0 (.nil)⟩
end Heavy.AllLow.R_363
namespace Heavy.AllLow.R_364
set_option maxHeartbeats 6000000
set_option maxRecDepth 16384
noncomputable def base : List Nat := [6528,17728,36352,38400,59392,61440]

noncomputable def page0 : List Op := [
  .pay ⟨26,[0,0,0,0,0,0,2,9,11,3,5,9,9,6,8,9],6,20,[]⟩
]
noncomputable def out0 : List Frame := []
theorem check0 : run base page0 [initial] = some out0 := by decide +kernel

noncomputable def pages : List (List Op) := [page0]
theorem certified : Certified base pages :=
  ⟨by decide +kernel, .more check0 (.nil)⟩
end Heavy.AllLow.R_364
namespace Heavy.AllLow.R_365
set_option maxHeartbeats 6000000
set_option maxRecDepth 16384
noncomputable def base : List Nat := [6528,18176,24768,43520,52224,61440]

noncomputable def page0 : List Op := [
  .pay ⟨91,[0,0,0,0,0,0,11,19,21,13,26,32,19,24,37,37],22,69,[]⟩
]
noncomputable def out0 : List Frame := []
theorem check0 : run base page0 [initial] = some out0 := by decide +kernel

noncomputable def pages : List (List Op) := [page0]
theorem certified : Certified base pages :=
  ⟨by decide +kernel, .more check0 (.nil)⟩
end Heavy.AllLow.R_365
namespace Heavy.AllLow.R_366
set_option maxHeartbeats 6000000
set_option maxRecDepth 16384
noncomputable def base : List Nat := [6528,21760,33984,36352,59392,61440]

noncomputable def page0 : List Op := [
  .pay ⟨80,[0,0,0,0,0,0,7,26,26,7,14,26,26,19,26,33],21,59,[]⟩
]
noncomputable def out0 : List Frame := []
theorem check0 : run base page0 [initial] = some out0 := by decide +kernel

noncomputable def pages : List (List Op) := [page0]
theorem certified : Certified base pages :=
  ⟨by decide +kernel, .more check0 (.nil)⟩
end Heavy.AllLow.R_366
namespace Heavy.AllLow.R_367
set_option maxHeartbeats 6000000
set_option maxRecDepth 16384
noncomputable def base : List Nat := [6528,24960,33120,43520,52224,61440]

noncomputable def page0 : List Op := [
  .pay ⟨86,[0,0,0,0,0,8,8,27,35,0,0,27,27,27,27,35],24,62,[]⟩
]
noncomputable def out0 : List Frame := []
theorem check0 : run base page0 [initial] = some out0 := by decide +kernel

noncomputable def pages : List (List Op) := [page0]
theorem certified : Certified base pages :=
  ⟨by decide +kernel, .more check0 (.nil)⟩
end Heavy.AllLow.R_367
namespace Heavy.AllLow.R_368
set_option maxHeartbeats 6000000
set_option maxRecDepth 16384
noncomputable def base : List Nat := [6528,27648,36352,41152,49920,61440]

noncomputable def page0 : List Op := [
  .pay ⟨149,[0,0,0,0,0,0,14,31,31,39,39,56,31,45,45,59],34,115,[]⟩
]
noncomputable def out0 : List Frame := []
theorem check0 : run base page0 [initial] = some out0 := by decide +kernel

noncomputable def pages : List (List Op) := [page0]
theorem certified : Certified base pages :=
  ⟨by decide +kernel, .more check0 (.nil)⟩
end Heavy.AllLow.R_368
namespace Heavy.AllLow.R_369
set_option maxHeartbeats 6000000
set_option maxRecDepth 16384
noncomputable def base : List Nat := [6528,32920,33120,38400,59392,61440]

noncomputable def page0 : List Op := [
  .pay ⟨38,[0,0,0,3,3,3,3,13,13,3,3,10,13,10,10,19],9,29,[]⟩
]
noncomputable def out0 : List Frame := []
theorem check0 : run base page0 [initial] = some out0 := by decide +kernel

noncomputable def pages : List (List Op) := [page0]
theorem certified : Certified base pages :=
  ⟨by decide +kernel, .more check0 (.nil)⟩
end Heavy.AllLow.R_369
namespace Heavy.AllLow.R_370
set_option maxHeartbeats 6000000
set_option maxRecDepth 16384
noncomputable def base : List Nat := [6528,32920,33120,43520,52224,61440]

noncomputable def page0 : List Op := [
  .pay ⟨46,[0,0,0,5,5,5,5,12,12,7,7,14,12,12,12,24],10,36,[]⟩
]
noncomputable def out0 : List Frame := []
theorem check0 : run base page0 [initial] = some out0 := by decide +kernel

noncomputable def pages : List (List Op) := [page0]
theorem certified : Certified base pages :=
  ⟨by decide +kernel, .more check0 (.nil)⟩
end Heavy.AllLow.R_370
namespace Heavy.AllLow.R_371
set_option maxHeartbeats 6000000
set_option maxRecDepth 16384
noncomputable def base : List Nat := [6528,33120,36352,38400,59392,61440]

noncomputable def page0 : List Op := [
  .pay ⟨26,[0,0,0,0,0,2,2,9,11,3,3,9,9,6,6,11],6,20,[]⟩
]
noncomputable def out0 : List Frame := []
theorem check0 : run base page0 [initial] = some out0 := by decide +kernel

noncomputable def pages : List (List Op) := [page0]
theorem certified : Certified base pages :=
  ⟨by decide +kernel, .more check0 (.nil)⟩
end Heavy.AllLow.R_371
namespace Heavy.AllLow.R_372
set_option maxHeartbeats 6000000
set_option maxRecDepth 16384
noncomputable def base : List Nat := [6528,33120,38400,43520,52224,61440]

noncomputable def page0 : List Op := [
  .pay ⟨52,[0,0,0,0,0,4,4,18,22,9,9,18,18,9,9,22],12,40,[]⟩
]
noncomputable def out0 : List Frame := []
theorem check0 : run base page0 [initial] = some out0 := by decide +kernel

noncomputable def pages : List (List Op) := [page0]
theorem certified : Certified base pages :=
  ⟨by decide +kernel, .more check0 (.nil)⟩
end Heavy.AllLow.R_372
namespace Heavy.AllLow.R_373
set_option maxHeartbeats 6000000
set_option maxRecDepth 16384
noncomputable def base : List Nat := [6672,10560,33376,33664,52224,61440]

noncomputable def page0 : List Op := [
  .pay ⟨120,[0,0,0,0,24,13,24,13,24,37,37,48,24,24,37,50],22,98,[]⟩
]
noncomputable def out0 : List Frame := []
theorem check0 : run base page0 [initial] = some out0 := by decide +kernel

noncomputable def pages : List (List Op) := [page0]
theorem certified : Certified base pages :=
  ⟨by decide +kernel, .more check0 (.nil)⟩
end Heavy.AllLow.R_373
namespace Heavy.AllLow.R_374
set_option maxHeartbeats 6000000
set_option maxRecDepth 16384
noncomputable def base : List Nat := [6688,7232,34432,34560,59392,61440]

noncomputable def page0 : List Op := [
  .pay ⟨122,[0,0,0,0,0,15,25,6,6,27,37,40,40,40,40,52],30,92,[]⟩
]
noncomputable def out0 : List Frame := []
theorem check0 : run base page0 [initial] = some out0 := by decide +kernel

noncomputable def pages : List (List Op) := [page0]
theorem certified : Certified base pages :=
  ⟨by decide +kernel, .more check0 (.nil)⟩
end Heavy.AllLow.R_374
namespace Heavy.AllLow.R_375
set_option maxHeartbeats 6000000
set_option maxRecDepth 16384
noncomputable def base : List Nat := [6688,9376,37056,41728,52224,61440]

noncomputable def page0 : List Op := [
  .enter 17025,
  .pay ⟨14,[2,0,0,0,0,4,1,3,1,3,3,3,5,5,5,5],3,11,[]⟩,
  .image [1,0,2,3,4,5,6,7,8,9,10,11,12,13,14,15] [17025],
  .image [0,2,1,3,4,5,6,7,8,9,10,11,12,13,14,15] [17026],
  .image [0,1,3,2,4,5,6,7,8,9,10,11,12,13,14,15] [17028],
  .image [0,1,2,4,3,5,6,7,8,9,10,11,12,13,14,15] [17032],
  .bundle [17280,20864,21120] 17280 ⟨86,[0,0,0,0,0,22,5,27,22,22,22,17,27,27,22,27],15,71,[]⟩,
  .image [0,1,2,3,4,5,8,9,6,7,11,10,13,12,14,15] [17280,20864,21120],
  .enter 32812,
  .enter 32817,
  .pay ⟨13,[2,0,2,2,2,4,3,3,3,3,3,3,3,3,3,5],0,11,[]⟩,
  .image [1,0,2,3,4,5,6,7,8,9,10,11,12,13,14,15] [32817],
  .image [0,4,2,3,1,5,6,7,8,9,10,11,12,13,14,15] [32817],
  .enter 34960,
  .enter 32866,
  .pay ⟨98,[8,16,13,13,13,29,19,24,13,21,21,27,21,30,23,34],1,84,[]⟩,
  .image [1,0,2,3,4,5,6,7,8,9,10,11,12,13,14,15] [32866],
  .enter 34305,
  .pay ⟨341,[45,19,64,64,45,83,45,90,45,90,76,76,92,92,59,130],19,277,[]⟩,
  .image [1,0,2,3,4,5,6,7,8,9,10,11,12,13,14,15] [34305],
  .enter 10308,
  .pay ⟨605,[0,0,135,0,21,152,135,135,69,107,114,173,173,204,135,225],93,512,[]⟩,
  .image [0,1,3,2,4,5,6,7,8,9,10,11,12,13,14,15] [10308],
  .enter 33409,
  .pay ⟨30,[5,3,3,3,3,8,3,8,3,8,5,8,9,9,6,11],2,25,[]⟩,
  .image [1,0,2,3,4,5,6,7,8,9,10,11,12,13,14,15] [33409],
  .enter 32806,
  .pay ⟨388,[0,42,84,42,42,112,51,93,51,79,75,103,94,108,90,150],42,304,[]⟩,
  .image [0,1,3,2,4,5,6,7,8,9,10,11,12,13,14,15] [32806],
  .image [1,0,2,3,4,5,6,7,8,9,10,11,12,13,14,15] [32806,32810],
  .enter 33057,
  .pay ⟨403,[74,0,44,44,44,118,44,88,74,74,88,95,116,109,86,160],37,343,[]⟩,
  .image [1,0,2,3,4,5,6,7,8,9,10,11,12,13,14,15] [33057],
  .pay ⟨613,[0,0,87,87,51,175,51,144,66,112,114,163,163,180,138,255],132,532,[16800]⟩,
  .image [0,4,2,3,1,5,6,7,8,9,10,11,12,13,14,15] [34960],
  .image [0,1,2,3,4,5,8,9,6,7,11,10,13,12,14,15] [34946,34960],
  .image [1,0,2,3,4,5,6,7,8,9,10,11,12,13,14,15] [34306,34946],
  .bundle [32866,34850,10336,43010] 10336 ⟨440,[0,75,39,39,0,137,75,75,78,101,75,101,101,153,78,192],72,368,[]⟩,
  .image [0,1,2,3,4,5,8,9,6,7,11,10,13,12,14,15] [10336,32866,34850,43010],
  .image [1,0,2,3,4,5,6,7,8,9,10,11,12,13,14,15] [32866,33058,33826,34850,37890,43010],
  .image [0,4,2,3,1,5,6,7,8,9,10,11,12,13,14,15] [32866,33058,33826,34850,37890,43010],
  .enter 34560,
  .pay ⟨836,[0,0,84,84,0,263,78,171,201,287,201,104,182,201,126,405],168,668,[]⟩,
  .image [0,1,2,3,4,5,8,9,6,7,11,10,13,12,14,15] [34560],
  .enter 33410,
  .pay ⟨50,[0,9,6,6,0,15,3,12,3,12,9,9,14,14,11,23],9,41,[]⟩,
  .image [1,0,2,3,4,5,6,7,8,9,10,11,12,13,14,15] [33410],
  .image [0,4,2,3,1,5,6,7,8,9,10,11,12,13,14,15] [33410],
  .bundle [33664,33184] 33664 ⟨58,[0,0,6,6,0,19,2,15,13,13,13,12,14,13,12,27],12,46,[]⟩,
  .image [0,1,2,3,4,5,8,9,6,7,11,10,13,12,14,15] [33664],
  .enter 33412,
  .pay ⟨4,[0,0,1,0,0,1,0,1,0,1,1,1,1,1,1,2],1,3,[]⟩,
  .image [0,1,3,2,4,5,6,7,8,9,10,11,12,13,14,15] [33412],
  .enter 5380,
  .pay ⟨265,[0,0,60,0,0,73,33,46,60,60,73,60,93,73,60,93],39,226,[]⟩,
  .image [0,1,3,2,4,5,6,7,8,9,10,11,12,13,14,15] [5380],
  .image [0,1,2,3,4,5,8,9,6,7,11,10,13,12,14,15] [5380,5384],
  .bundle [5636,5640] 5636 ⟨99,[0,0,18,18,0,24,11,17,7,25,24,18,32,34,21,39],18,81,[]⟩,
  .image [0,1,2,3,4,5,8,9,6,7,11,10,13,12,14,15] [5636,5640],
  .enter 35841,
  .enter 32810,
  .pay ⟨56,[6,6,6,12,0,16,7,11,11,11,11,13,16,18,10,22],6,44,[]⟩,
  .image [0,1,3,2,4,5,6,7,8,9,10,11,12,13,14,15] [32810],
  .image [0,4,2,3,1,5,6,7,8,9,10,11,12,13,14,15] [32806,32810],
  .pay ⟨350,[29,0,51,51,0,101,40,65,40,65,83,83,101,101,65,145],75,311,[]⟩
]
noncomputable def out0 : List Frame := [⟨[32812],[],[10372,10376,5636,5640,10308,10312,5384,5380,33416,33412,33472,33664,33184,33424,33409,33410,35008,34560,32880,33072,33840,34864,37904,43024,32865,33057,33825,34849,37889,43009,5408,33058,33826,37890,32866,34850,10336,43010,34305,34945,34306,34320,34946,34960,32803,32818,32817,17088,25152,25216,17280,20864,21120,17040,17032,17028,17026,17025],[35841]⟩,⟨[],[],[17088,25152,25216,17280,20864,21120,17040,17032,17028,17026,17025],[32812]⟩]
theorem check0 : run base page0 [initial] = some out0 := by decide +kernel

noncomputable def page1 : List Op := [
  .image [1,0,2,3,4,5,6,7,8,9,10,11,12,13,14,15] [35841],
  .image [0,4,2,3,1,5,6,7,8,9,10,11,12,13,14,15] [35842],
  .bundle [34308,34312,35844,35848] 34308 ⟨142,[0,0,21,21,0,40,0,19,0,21,22,21,60,61,42,63],39,103,[]⟩,
  .image [0,1,2,3,4,5,8,9,6,7,11,10,13,12,14,15] [34308,34312],
  .enter 16800,
  .pay ⟨306,[0,0,32,32,0,99,10,77,67,66,67,65,76,68,67,143],64,243,[16992]⟩,
  .image [0,1,2,3,4,5,8,9,6,7,11,10,13,12,14,15] [16800],
  .enter 36096,
  .pay ⟨28,[0,0,3,3,0,9,4,4,6,6,6,6,7,9,3,13],6,24,[16736]⟩,
  .image [0,1,2,3,4,5,8,9,6,7,11,10,13,12,14,15] [36096],
  .enter 33313,
  .pay ⟨271,[27,0,30,30,0,82,30,55,27,54,55,54,81,79,81,111],51,223,[16736]⟩,
  .image [1,0,2,3,4,5,6,7,8,9,10,11,12,13,14,15] [33313],
  .image [0,4,2,3,1,5,6,7,8,9,10,11,12,13,14,15] [33314],
  .image [0,1,2,3,4,5,8,9,6,7,11,10,13,12,14,15] [33313,33314,33328],
  .enter 32809,
  .pay ⟨130,[12,0,12,24,0,40,15,25,21,27,25,27,36,40,30,54],24,106,[]⟩,
  .image [0,1,3,2,4,5,6,7,8,9,10,11,12,13,14,15] [32809],
  .image [1,0,2,3,4,5,6,7,8,9,10,11,12,13,14,15] [32805,32809],
  .image [0,4,2,3,1,5,6,7,8,9,10,11,12,13,14,15] [32806,32810],
  .enter 41473,
  .pay ⟨40,[3,0,6,6,0,12,4,8,3,8,7,8,12,13,9,16],9,35,[]⟩,
  .image [0,1,2,3,4,5,8,9,6,7,11,10,13,12,14,15] [41473],
  .image [1,0,2,3,4,5,6,7,8,9,10,11,12,13,14,15] [36993,41473],
  .image [0,4,2,3,1,5,6,7,8,9,10,11,12,13,14,15] [36994,41474],
  .enter 33060,
  .pay ⟨68,[0,0,16,0,0,23,5,12,16,11,14,12,22,19,13,29],16,57,[]⟩,
  .image [0,1,3,2,4,5,6,7,8,9,10,11,12,13,14,15] [33060],
  .image [0,1,2,3,4,5,8,9,6,7,11,10,13,12,14,15] [33060,33064],
  .enter 16736,
  .enter 34368,
  .enter 35200,
  .enter 5382,
  .enter 5385,
  .enter 10314,
  .pay ⟨60,[9,9,9,18,0,21,14,11,14,11,14,14,14,14,11,21],0,0,[]⟩,
  .enter 17034,
  .pay ⟨57,[6,6,12,12,6,18,8,13,12,13,12,11,15,14,13,21],0,0,[]⟩,
  .pay ⟨402,[72,36,72,72,36,120,62,74,77,77,89,77,128,119,107,138],0,0,[]⟩,
  .image [4,1,2,3,0,5,6,7,8,9,10,11,12,13,14,15] [5385],
  .pay ⟨65,[6,12,15,9,6,19,12,13,12,15,14,13,18,19,16,22],0,0,[]⟩,
  .image [0,1,3,2,4,5,6,7,8,9,10,11,12,13,14,15] [5382],
  .image [1,0,2,3,4,5,6,7,8,9,10,11,12,13,14,15] [5382,5386],
  .image [0,4,2,3,1,5,6,7,8,9,10,11,12,13,14,15] [5382,5386],
  .pay ⟨57,[6,6,12,12,6,18,12,13,8,13,11,12,14,15,13,21],0,0,[]⟩,
  .enter 33120,
  .pay ⟨16,[0,0,0,0,0,7,6,1,6,3,4,3,3,4,3,6],3,0,[]⟩,
  .enter 35104,
  .pay ⟨119,[0,0,0,0,0,41,22,22,41,14,27,41,24,29,15,51],27,0,[]⟩,
  .enter 17056,
  .pay ⟨150,[0,0,0,0,0,48,17,39,13,39,25,23,40,38,39,69],33,0,[]⟩,
  .pay ⟨288,[0,0,39,39,0,91,27,39,13,53,53,39,105,105,79,119],78,276,[]⟩,
  .image [0,1,2,3,4,5,8,9,6,7,11,10,13,12,14,15] [34368],
  .pay ⟨22,[0,0,3,3,0,7,1,3,1,3,3,3,9,9,7,9],6,20,[33120]⟩,
  .enter 17056,
  .pay ⟨40,[0,0,0,0,0,15,2,11,3,9,9,6,12,13,10,15],10,35,[]⟩,
  .enter 6432,
  .pay ⟨541,[0,0,0,0,0,142,51,79,114,114,103,117,168,217,78,243],156,463,[]⟩,
  .image [0,1,2,3,4,5,8,9,6,7,11,10,13,12,14,15] [6432],
  .pay ⟨734,[0,0,99,99,0,231,71,137,79,145,137,137,221,229,155,305],198,686,[34368,35200]⟩,
  .image [0,2,1,3,4,5,6,7,8,9,10,11,12,13,14,15] [32812],
  .image [0,1,2,4,3,5,6,7,8,9,10,11,12,13,14,15] [32810,32812],
  .image [1,0,2,3,4,5,6,7,8,9,10,11,12,13,14,15] [32810,32818],
  .image [0,1,3,2,4,5,6,7,8,9,10,11,12,13,14,15] [32809,32810,32820],
  .image [0,2,1,3,4,5,6,7,8,9,10,11,12,13,14,15] [32805]
]
noncomputable def out1 : List Frame := [⟨[],[],[17088,25152,25216,17280,20864,21120,17040,17032,17028,17026,17025],[32803,32805,32806,32824,32809,32817,32818,32820,32810,32812]⟩]
theorem check1 : run base page1 out0 = some out1 := by decide +kernel

noncomputable def page2 : List Op := [
  .enter 5384,
  .pay ⟨265,[0,0,0,60,0,73,33,46,60,60,73,60,93,73,60,93],39,226,[]⟩,
  .image [0,1,3,2,4,5,6,7,8,9,10,11,12,13,14,15] [5384],
  .image [0,1,2,3,4,5,8,9,6,7,11,10,13,12,14,15] [5380,5384],
  .image [0,2,1,3,4,5,6,7,8,9,10,11,12,13,14,15] [5380,10308],
  .image [1,0,2,3,4,5,6,7,8,9,10,11,12,13,14,15] [5378,10306],
  .image [0,1,2,4,3,5,6,7,8,9,10,11,12,13,14,15] [5384,10312],
  .bundle [21760,5888] 5888 ⟨217,[0,0,0,0,0,47,13,60,55,55,55,47,68,63,63,76],39,178,[]⟩,
  .image [0,1,2,3,4,5,8,9,6,7,11,10,13,12,14,15] [5888,21760],
  .enter 35841,
  .enter 32880,
  .pay ⟨142,[0,0,0,0,21,40,21,21,0,19,21,22,61,60,42,63],39,103,[]⟩,
  .image [0,1,2,3,4,5,8,9,6,7,11,10,13,12,14,15] [32880],
  .image [0,1,2,4,3,5,6,7,8,9,10,11,12,13,14,15] [32880,33072],
  .image [0,1,3,2,4,5,6,7,8,9,10,11,12,13,14,15] [32872,33064],
  .image [0,2,1,3,4,5,6,7,8,9,10,11,12,13,14,15] [32868,33060],
  .enter 10560,
  .pay ⟨12,[0,0,0,0,0,3,3,3,3,2,3,3,4,4,2,4],2,10,[]⟩,
  .image [0,1,2,3,4,5,8,9,6,7,11,10,13,12,14,15] [10560],
  .enter 33424,
  .pay ⟨4,[0,0,0,0,1,1,0,1,0,1,1,1,1,1,1,2],1,3,[]⟩,
  .image [0,1,2,4,3,5,6,7,8,9,10,11,12,13,14,15] [33424],
  .image [0,1,3,2,4,5,6,7,8,9,10,11,12,13,14,15] [33416],
  .image [0,2,1,3,4,5,6,7,8,9,10,11,12,13,14,15] [33412],
  .bundle [17984,5696,9792,18048] 17984 ⟨114,[0,0,0,0,0,18,29,29,11,29,29,20,47,38,29,40],27,87,[]⟩,
  .image [0,1,2,3,4,5,8,9,6,7,11,10,13,12,14,15] [5696,9792,17984,18048],
  .enter 5648,
  .pay ⟨25,[0,0,0,0,6,4,0,4,0,6,7,3,12,10,9,9],6,19,[]⟩,
  .image [0,1,2,4,3,5,6,7,8,9,10,11,12,13,14,15] [5648],
  .image [0,1,2,3,4,5,8,9,6,7,11,10,13,12,14,15] [5640,5648],
  .image [0,1,3,2,4,5,6,7,8,9,10,11,12,13,14,15] [5640,10376],
  .image [0,2,1,3,4,5,6,7,8,9,10,11,12,13,14,15] [5636,10372],
  .enter 5504,
  .pay ⟨89,[0,0,0,0,0,23,5,28,23,23,23,23,28,23,23,28],15,74,[]⟩,
  .image [0,1,2,3,4,5,8,9,6,7,11,10,13,12,14,15] [5504],
  .enter 5633,
  .pay ⟨212,[51,0,0,0,0,41,18,41,33,51,74,51,69,56,33,84],36,176,[]⟩,
  .image [0,1,2,3,4,5,8,9,6,7,11,10,13,12,14,15] [5633],
  .enter 33120,
  .pay ⟨40,[0,0,0,0,0,13,12,7,12,9,10,9,9,10,3,18],9,34,[]⟩,
  .bundle [32865,33313] 32865 ⟨358,[54,0,0,0,0,90,54,71,1,74,74,73,121,123,51,160],108,286,[6432]⟩,
  .image [0,1,2,3,4,5,8,9,6,7,11,10,13,12,14,15] [32865,33313],
  .enter 33409,
  .pay ⟨141,[19,0,0,0,0,38,11,30,11,30,38,38,35,35,24,65],38,127,[28673]⟩,
  .enter 32936,
  .pay ⟨206,[0,0,0,48,0,64,1,49,17,33,31,47,62,62,76,94],48,158,[]⟩,
  .image [0,1,3,2,4,5,6,7,8,9,10,11,12,13,14,15] [32936],
  .image [0,1,2,3,4,5,8,9,6,7,11,10,13,12,14,15] [32932,32936],
  .image [0,2,1,3,4,5,6,7,8,9,10,11,12,13,14,15] [32932,33316],
  .image [0,1,2,4,3,5,6,7,8,9,10,11,12,13,14,15] [32936,33320],
  .pay ⟨298,[0,0,0,0,0,70,24,59,24,59,77,77,92,92,75,123],105,259,[]⟩,
  .image [1,0,2,3,4,5,6,7,8,9,10,11,12,13,14,15] [35841],
  .image [0,2,1,3,4,5,6,7,8,9,10,11,12,13,14,15] [35842],
  .image [0,1,3,2,4,5,6,7,8,9,10,11,12,13,14,15] [35844],
  .image [0,1,2,4,3,5,6,7,8,9,10,11,12,13,14,15] [35848],
  .enter 34306,
  .enter 32880,
  .pay ⟨43,[0,0,0,0,6,12,6,6,0,6,6,6,19,19,13,19],12,31,[]⟩,
  .image [0,1,2,4,3,5,6,7,8,9,10,11,12,13,14,15] [32880],
  .image [0,1,3,2,4,5,6,7,8,9,10,11,12,13,14,15] [32872],
  .image [2,1,0,3,4,5,6,7,8,9,10,11,12,13,14,15] [32868],
  .enter 33057,
  .pay ⟨142,[21,0,0,0,0,40,0,19,21,21,22,21,60,61,42,63],39,103,[]⟩,
  .image [2,1,0,3,4,5,6,7,8,9,10,11,12,13,14,15] [33057],
  .image [0,1,3,2,4,5,6,7,8,9,10,11,12,13,14,15] [33060]
]
noncomputable def out2 : List Frame := [⟨[34306],[],[32865,32868,32872,32880,35856,35848,35844,35842,35841,10432,26688,21760,5888,5392,10320,5377,10305,5378,10306,10308,10312,5380,5384,32803,32805,32806,32824,32809,32817,32818,32820,32810,32812,17088,25152,25216,17280,20864,21120,17040,17032,17028,17026,17025],[33064,33060,33057]⟩,⟨[],[],[35856,35848,35844,35842,35841,10432,26688,21760,5888,5392,10320,5377,10305,5378,10306,10308,10312,5380,5384,32803,32805,32806,32824,32809,32817,32818,32820,32810,32812,17088,25152,25216,17280,20864,21120,17040,17032,17028,17026,17025],[34306]⟩]
theorem check2 : run base page2 out1 = some out2 := by decide +kernel

noncomputable def page3 : List Op := [
  .image [0,1,2,4,3,5,6,7,8,9,10,11,12,13,14,15] [33064],
  .enter 32866,
  .pay ⟨27,[0,6,0,0,0,9,6,6,2,6,6,4,8,6,4,13],5,22,[]⟩,
  .bundle [34960,34945,34948,34952] 34960 ⟨86,[9,9,9,9,9,18,10,19,15,24,19,19,25,30,16,32],9,75,[33058]⟩,
  .enter 5440,
  .pay ⟨322,[0,12,0,0,0,73,81,55,81,81,88,69,99,106,51,114],54,268,[]⟩,
  .enter 33120,
  .pay ⟨81,[0,0,0,0,0,27,26,14,26,18,20,18,18,20,6,37],17,69,[17056]⟩,
  .enter 33424,
  .pay ⟨4,[0,0,0,0,1,1,0,1,0,1,1,1,1,1,1,2],1,3,[]⟩,
  .image [0,1,2,4,3,5,6,7,8,9,10,11,12,13,14,15] [33424],
  .image [0,1,3,2,4,5,6,7,8,9,10,11,12,13,14,15] [33416],
  .image [2,1,0,3,4,5,6,7,8,9,10,11,12,13,14,15] [33412],
  .enter 32944,
  .pay ⟨413,[0,18,0,0,96,128,0,96,21,71,57,71,143,132,150,189],96,317,[]⟩,
  .image [0,1,2,4,3,5,6,7,8,9,10,11,12,13,14,15] [32944],
  .image [0,1,3,2,4,5,6,7,8,9,10,11,12,13,14,15] [32936],
  .image [2,1,0,3,4,5,6,7,8,9,10,11,12,13,14,15] [32932],
  .bundle [16992,17056] 16992 ⟨109,[0,0,0,0,0,29,26,26,2,28,26,26,26,28,26,51],29,80,[]⟩,
  .enter 33058,
  .pay ⟨101,[0,15,0,0,0,28,6,19,15,21,23,19,33,31,16,43],30,87,[10370]⟩,
  .bundle [10816,19072] 19072 ⟨86,[0,0,0,0,0,22,22,22,5,27,22,22,22,27,22,27],15,71,[]⟩,
  .enter 10370,
  .pay ⟨116,[0,27,0,0,0,23,9,30,5,34,31,27,32,32,31,45],21,95,[]⟩,
  .enter 5504,
  .pay ⟨461,[0,8,0,0,0,107,25,140,115,115,123,99,140,131,123,156],83,378,[]⟩,
  .enter 7424,
  .pay ⟨800,[0,69,0,0,0,161,123,152,201,201,230,210,228,257,105,297],141,659,[]⟩,
  .enter 34946,
  .pay ⟨63,[0,16,0,0,0,16,1,17,1,17,16,16,14,14,13,31],16,57,[11328]⟩,
  .enter 32930,
  .pay ⟨18,[0,4,0,0,0,5,0,4,0,4,3,3,6,6,5,8],5,14,[]⟩,
  .enter 5633,
  .pay ⟨96,[26,0,0,0,0,16,3,19,3,29,29,13,42,32,26,32],22,77,[]⟩,
  .image [2,1,0,3,4,5,6,7,8,9,10,11,12,13,14,15] [5633],
  .image [0,1,3,2,4,5,6,7,8,9,10,11,12,13,14,15] [5636],
  .image [0,1,2,4,3,5,6,7,8,9,10,11,12,13,14,15] [5640],
  .enter 34849,
  .pay ⟨406,[111,39,0,0,0,130,47,66,25,64,85,111,101,125,81,192],84,341,[]⟩,
  .image [2,1,0,3,4,5,6,7,8,9,10,11,12,13,14,15] [34849],
  .image [0,1,3,2,4,5,6,7,8,9,10,11,12,13,14,15] [34852],
  .image [0,1,2,4,3,5,6,7,8,9,10,11,12,13,14,15] [34856],
  .pay ⟨2091,[0,61,0,0,0,488,215,337,116,543,575,392,668,691,479,871],732,1812,[35200]⟩,
  .image [1,0,2,3,4,5,6,7,8,9,10,11,12,13,14,15] [34306],
  .image [0,1,2,3,4,5,8,9,6,7,11,10,13,12,14,15] [34305,34306],
  .image [0,2,1,3,4,5,6,7,8,9,10,11,12,13,14,15] [34306,34946],
  .image [0,1,3,2,4,5,6,7,8,9,10,11,12,13,14,15] [34308,34948],
  .image [0,1,2,4,3,5,6,7,8,9,10,11,12,13,14,15] [34312,34952],
  .enter 5640,
  .pay ⟨25,[0,0,0,6,0,4,0,4,0,6,7,3,12,10,9,9],6,19,[]⟩,
  .image [0,1,3,2,4,5,6,7,8,9,10,11,12,13,14,15] [5640],
  .image [0,1,2,3,4,5,8,9,6,7,11,10,13,12,14,15] [5636,5640],
  .image [0,2,1,3,4,5,6,7,8,9,10,11,12,13,14,15] [5636,10372],
  .image [1,0,2,3,4,5,6,7,8,9,10,11,12,13,14,15] [5634,10370],
  .image [0,1,2,4,3,5,6,7,8,9,10,11,12,13,14,15] [5640,10376],
  .enter 33416,
  .pay ⟨25,[0,0,0,6,0,6,0,6,0,6,6,6,7,7,7,13],6,19,[]⟩,
  .image [0,1,3,2,4,5,6,7,8,9,10,11,12,13,14,15] [33416],
  .image [0,2,1,3,4,5,6,7,8,9,10,11,12,13,14,15] [33412],
  .image [1,0,2,3,4,5,6,7,8,9,10,11,12,13,14,15] [33410],
  .image [0,1,2,4,3,5,6,7,8,9,10,11,12,13,14,15] [33416],
  .enter 10560,
  .pay ⟨12,[0,0,0,0,0,3,3,3,3,2,3,3,4,4,2,4],2,10,[]⟩,
  .image [0,1,2,3,4,5,8,9,6,7,11,10,13,12,14,15] [10560],
  .bundle [18816,6528,10624,19072,6784,10880] 18816 ⟨37,[0,0,0,0,0,6,3,9,9,9,6,9,13,16,10,13],9,28,[]⟩
]
noncomputable def out3 : List Frame := [⟨[],[],[5440,10560,33424,33409,33410,33412,33416,5648,10384,5633,10369,5634,10370,10372,10376,5636,5640,34320,34960,34312,34952,34308,34948,34945,34946,34305,34306,35856,35848,35844,35842,35841,10432,26688,21760,5888,5392,10320,5377,10305,5378,10306,10308,10312,5380,5384,32803,32805,32806,32824,32809,32817,32818,32820,32810,32812,17088,25152,25216,17280,20864,21120,17040,17032,17028,17026,17025],[18816,6528,10624,19072,6784,10880]⟩]
theorem check3 : run base page3 out2 = some out3 := by decide +kernel

noncomputable def page4 : List Op := [
  .image [0,1,2,3,4,5,8,9,6,7,11,10,13,12,14,15] [6528,6784,10624,10880,18816,19072],
  .enter 33058,
  .pay ⟨56,[0,14,0,0,0,19,5,10,14,9,11,9,19,16,11,25],12,49,[16992]⟩,
  .image [1,0,2,3,4,5,6,7,8,9,10,11,12,13,14,15] [33058],
  .image [0,1,2,3,4,5,8,9,6,7,11,10,13,12,14,15] [33057,33058],
  .image [0,2,1,3,4,5,6,7,8,9,10,11,12,13,14,15] [32866,33058],
  .image [0,1,3,2,4,5,6,7,8,9,10,11,12,13,14,15] [32868,33060],
  .image [0,1,2,4,3,5,6,7,8,9,10,11,12,13,14,15] [32872,33064],
  .enter 16800,
  .pay ⟨186,[0,0,0,0,0,63,10,49,39,38,39,29,56,56,47,71],52,159,[10336,16992]⟩,
  .image [0,1,2,3,4,5,8,9,6,7,11,10,13,12,14,15] [16800],
  .enter 5504,
  .pay ⟨89,[0,0,0,0,0,23,5,28,23,23,23,23,28,23,23,28],15,74,[]⟩,
  .image [0,1,2,3,4,5,8,9,6,7,11,10,13,12,14,15] [5504],
  .enter 32929,
  .pay ⟨271,[55,0,0,0,0,82,1,56,15,42,40,54,93,93,105,121],68,216,[16736,34368]⟩,
  .image [1,0,2,3,4,5,6,7,8,9,10,11,12,13,14,15] [32929],
  .image [0,1,2,3,4,5,8,9,6,7,11,10,13,12,14,15] [32929,32930],
  .image [0,2,1,3,4,5,6,7,8,9,10,11,12,13,14,15] [32930,33314],
  .image [0,1,3,2,4,5,6,7,8,9,10,11,12,13,14,15] [32932,33316],
  .image [0,1,2,4,3,5,6,7,8,9,10,11,12,13,14,15] [32936,33320],
  .enter 7424,
  .pay ⟨463,[0,0,0,0,0,115,78,79,114,114,115,150,153,154,75,153],81,382,[]⟩,
  .image [0,1,2,3,4,5,8,9,6,7,11,10,13,12,14,15] [7424],
  .enter 34849,
  .pay ⟨396,[81,0,0,0,0,120,42,61,39,59,61,101,116,154,96,177],99,336,[16736]⟩,
  .image [1,0,2,3,4,5,6,7,8,9,10,11,12,13,14,15] [34849],
  .image [0,1,2,3,4,5,8,9,6,7,11,10,13,12,14,15] [34849,34850],
  .image [0,2,1,3,4,5,6,7,8,9,10,11,12,13,14,15] [33826,34850],
  .image [0,1,3,2,4,5,6,7,8,9,10,11,12,13,14,15] [33828,34852],
  .image [0,1,2,4,3,5,6,7,8,9,10,11,12,13,14,15] [33832,34856],
  .enter 35008,
  .pay ⟨518,[0,0,0,0,0,134,108,158,21,105,71,108,171,155,108,237],147,434,[16736]⟩,
  .image [0,1,2,3,4,5,8,9,6,7,11,10,13,12,14,15] [35008],
  .bundle [9312,33888] 9312 ⟨261,[0,0,0,0,0,68,54,54,22,36,54,47,110,85,42,118],75,228,[16736,17056]⟩,
  .image [0,1,2,3,4,5,8,9,6,7,11,10,13,12,14,15] [9312,33888],
  .enter 35904,
  .pay ⟨36,[0,0,0,0,0,10,8,8,5,5,8,8,13,10,5,16],10,31,[16736]⟩,
  .image [0,1,2,3,4,5,8,9,6,7,11,10,13,12,14,15] [35904],
  .enter 33376,
  .pay ⟨55,[0,0,0,0,0,21,21,12,0,21,10,11,13,12,11,23],11,46,[5408,20768]⟩,
  .image [0,1,2,3,4,5,8,9,6,7,11,10,13,12,14,15] [33376],
  .enter 34912,
  .pay ⟨267,[0,0,0,0,0,89,82,54,28,35,54,89,54,75,47,129],49,218,[]⟩,
  .image [0,1,2,3,4,5,8,9,6,7,11,10,13,12,14,15] [34912],
  .enter 33472,
  .pay ⟨72,[0,0,0,0,0,19,17,19,2,19,16,17,17,18,14,33],20,66,[16736]⟩,
  .image [0,1,2,3,4,5,8,9,6,7,11,10,13,12,14,15] [33472],
  .enter 33120,
  .pay ⟨129,[0,0,0,0,0,43,38,24,38,24,29,29,33,33,14,57],29,114,[17056]⟩,
  .enter 5408,
  .pay ⟨355,[0,0,0,0,0,103,27,52,75,75,100,75,102,100,75,174],78,277,[]⟩,
  .image [0,1,2,3,4,5,8,9,6,7,11,10,13,12,14,15] [5408],
  .enter 17056,
  .pay ⟨40,[0,0,0,0,0,15,2,11,3,9,9,6,12,13,10,15],10,35,[16736]⟩,
  .enter 49185,
  .pay ⟨18,[5,0,0,0,0,6,1,4,1,4,3,3,5,5,6,8],4,16,[16736]⟩,
  .image [1,0,2,3,4,5,6,7,8,9,10,11,12,13,14,15] [49185],
  .image [0,2,1,3,4,5,6,7,8,9,10,11,12,13,14,15] [49186],
  .image [0,1,3,2,4,5,6,7,8,9,10,11,12,13,14,15] [49188],
  .image [0,1,2,4,3,5,6,7,8,9,10,11,12,13,14,15] [49192],
  .enter 32992,
  .pay ⟨330,[0,0,0,0,0,99,99,99,16,81,48,65,85,84,68,149],82,282,[20768]⟩,
  .image [0,1,2,3,4,5,8,9,6,7,11,10,13,12,14,15] [32992],
  .pay ⟨222,[0,0,0,0,0,52,13,39,13,39,46,46,85,85,66,92],78,216,[16736,34368,35200]⟩
]
noncomputable def out4 : List Frame := []
theorem check4 : run base page4 out3 = some out4 := by decide +kernel

noncomputable def pages : List (List Op) := [page0,page1,page2,page3,page4]
theorem certified : Certified base pages :=
  ⟨by decide +kernel, .more check0 (.more check1 (.more check2 (.more check3 (.more check4 (.nil)))))⟩
end Heavy.AllLow.R_375
namespace Heavy.AllLow.R_376
set_option maxHeartbeats 6000000
set_option maxRecDepth 16384
noncomputable def base : List Nat := [6688,10384,37056,41728,52224,61440]

noncomputable def page0 : List Op := [
  .pay ⟨43,[0,0,0,0,6,6,0,6,0,6,6,12,19,19,19,19],12,31,[]⟩
]
noncomputable def out0 : List Frame := []
theorem check0 : run base page0 [initial] = some out0 := by decide +kernel

noncomputable def pages : List (List Op) := [page0]
theorem certified : Certified base pages :=
  ⟨by decide +kernel, .more check0 (.nil)⟩
end Heavy.AllLow.R_376
namespace Heavy.AllLow.R_377
set_option maxHeartbeats 6000000
set_option maxRecDepth 16384
noncomputable def base : List Nat := [6688,13376,18048,34560,59392,61440]

noncomputable def page0 : List Op := [
  .pay ⟨65,[0,0,0,0,0,16,6,6,6,25,12,16,22,25,22,22],15,50,[]⟩
]
noncomputable def out0 : List Frame := []
theorem check0 : run base page0 [initial] = some out0 := by decide +kernel

noncomputable def pages : List (List Op) := [page0]
theorem certified : Certified base pages :=
  ⟨by decide +kernel, .more check0 (.nil)⟩
end Heavy.AllLow.R_377
namespace Heavy.AllLow.R_378
set_option maxHeartbeats 6000000
set_option maxRecDepth 16384
noncomputable def base : List Nat := [6688,32824,37056,41728,52224,61440]

noncomputable def page0 : List Op := [
  .enter 32806,
  .pay ⟨250,[0,33,33,33,33,73,33,33,45,52,45,52,73,78,78,111],21,196,[]⟩,
  .image [1,0,2,3,4,5,6,7,8,9,10,11,12,13,14,15] [32806],
  .image [0,2,1,3,4,5,6,7,8,9,10,11,12,13,14,15] [32805],
  .enter 33286,
  .bundle [34945,32929,32865,33409,34881,33345] 34945 ⟨307,[39,39,39,52,52,91,48,48,39,78,39,78,99,90,90,112],0,268,[]⟩,
  .bundle [34821,33285] 34821 ⟨544,[63,63,126,105,105,112,78,78,63,133,63,133,166,144,144,222],21,460,[]⟩,
  .image [0,2,1,3,4,5,6,7,8,9,10,11,12,13,14,15] [33285,34821],
  .pay ⟨1052,[0,84,84,168,168,224,111,111,126,266,168,224,338,297,339,492],168,884,[33057,35073]⟩,
  .image [1,0,2,3,4,5,6,7,8,9,10,11,12,13,14,15] [33286],
  .image [0,1,2,3,4,5,6,7,10,11,8,9,12,14,13,15] [33285,33286],
  .image [0,2,1,3,4,5,6,7,8,9,10,11,12,13,14,15] [33285,34821],
  .enter 34884,
  .pay ⟨201,[0,0,18,30,30,44,36,18,30,44,18,50,63,61,49,97],42,159,[]⟩,
  .image [0,1,2,3,4,5,7,6,8,9,10,11,12,13,14,15] [34884],
  .image [0,2,1,3,4,5,6,7,8,9,10,11,12,13,14,15] [34884,34948],
  .image [0,1,2,3,4,5,6,7,10,11,8,9,12,14,13,15] [34882,34884,34946,34948],
  .image [1,0,2,3,4,5,6,7,8,9,10,11,12,13,14,15] [33346,33410,34882,34946],
  .enter 32868,
  .pay ⟨1274,[0,0,102,153,153,347,204,102,183,275,183,275,377,366,366,621],276,998,[]⟩,
  .image [0,1,2,3,4,5,7,6,8,9,10,11,12,13,14,15] [32868],
  .image [0,2,1,3,4,5,6,7,8,9,10,11,12,13,14,15] [32868,32932],
  .image [1,0,2,3,4,5,6,7,8,9,10,11,12,13,14,15] [32866,32930],
  .enter 5384,
  .pay ⟨32,[0,0,0,8,2,8,3,3,6,6,6,6,12,9,9,14],6,26,[]⟩,
  .image [0,1,2,4,3,5,6,7,8,9,10,11,12,13,14,15] [5384],
  .enter 10384,
  .enter 17032,
  .pay ⟨14,[0,0,0,3,3,3,1,4,1,4,1,4,4,4,4,5],2,12,[]⟩,
  .enter 9312,
  .pay ⟨508,[0,0,0,39,129,142,90,90,69,82,90,142,142,159,129,198],78,430,[]⟩,
  .enter 10312,
  .pay ⟨98,[0,0,0,18,18,19,18,18,6,25,20,38,19,24,20,43],17,81,[]⟩,
  .enter 16800,
  .pay ⟨223,[0,0,0,30,46,62,37,53,53,55,39,55,55,55,55,85],30,193,[]⟩,
  .enter 9376,
  .pay ⟨99,[0,0,0,18,18,24,5,23,13,19,18,24,32,34,21,39],18,81,[]⟩,
  .enter 17040,
  .pay ⟨254,[0,0,0,30,67,59,23,60,36,59,38,60,76,67,68,98],37,217,[]⟩,
  .enter 10320,
  .pay ⟨179,[0,0,0,13,45,38,32,32,13,38,25,57,57,45,25,83],39,140,[]⟩,
  .enter 10376,
  .pay ⟨86,[0,0,0,15,15,25,4,19,4,14,10,25,22,27,18,41],20,66,[]⟩,
  .enter 33297,
  .pay ⟨153,[15,0,0,20,37,29,15,32,15,39,37,46,39,32,37,67],25,128,[]⟩,
  .image [1,0,2,3,4,5,6,7,8,9,10,11,12,13,14,15] [33297],
  .image [0,2,1,3,4,5,6,7,8,9,10,11,12,13,14,15] [33298],
  .pay ⟨50,[0,0,0,7,8,11,5,6,5,9,11,15,15,12,17,24],11,43,[6408,16976]⟩,
  .image [0,1,2,4,3,5,6,7,8,9,10,11,12,13,14,15] [10384],
  .image [0,1,2,3,4,5,7,6,8,9,10,11,12,13,14,15] [10376,10384],
  .image [0,1,2,3,4,5,6,7,10,11,8,9,12,14,13,15] [10312,10320,10376,10384],
  .enter 16800,
  .enter 35073,
  .pay ⟨519,[40,0,0,77,77,115,46,46,111,109,40,118,177,164,133,250],114,405,[]⟩,
  .image [1,0,2,3,4,5,6,7,8,9,10,11,12,13,14,15] [35073],
  .image [0,2,1,3,4,5,6,7,8,9,10,11,12,13,14,15] [35074],
  .enter 16736,
  .pay ⟨58,[0,0,0,7,7,19,12,12,12,12,8,8,19,7,15,27],12,46,[]⟩,
  .enter 9376,
  .pay ⟨34,[0,0,0,7,7,13,2,8,6,6,6,6,9,7,7,15],6,28,[]⟩,
  .pay ⟨89,[0,0,0,12,12,20,6,6,9,17,6,14,38,33,30,45],24,71,[9312]⟩,
  .image [0,1,2,3,4,5,7,6,8,9,10,11,12,13,14,15] [16800],
  .image [0,1,2,3,4,5,6,7,10,11,8,9,12,14,13,15] [16736,16800],
  .pay ⟨214,[0,0,0,28,28,49,12,12,21,42,21,42,81,69,69,109],63,172,[]⟩
]
noncomputable def out0 : List Frame := []
theorem check0 : run base page0 [initial] = some out0 := by decide +kernel

noncomputable def pages : List (List Op) := [page0]
theorem certified : Certified base pages :=
  ⟨by decide +kernel, .more check0 (.nil)⟩
end Heavy.AllLow.R_378
