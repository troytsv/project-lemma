module

public import Lemma040.Route

@[expose] public section

namespace Heavy.AllLow.R_1198
set_option maxHeartbeats 6000000
set_option maxRecDepth 16384
noncomputable def base : List Nat := [32824,33216,38400,43520,52224,61440]

noncomputable def page0 : List Op := [
  .enter 6288,
  .pay ⟨124,[0,0,0,8,50,8,8,50,8,21,21,42,42,21,21,58],24,100,[]⟩,
  .image [0,1,2,4,3,5,6,7,8,9,10,11,12,13,14,15] [6288],
  .image [0,1,2,3,4,5,7,6,8,9,10,11,12,13,14,15] [6280,6288],
  .image [0,1,2,3,4,5,6,7,8,9,12,13,10,11,14,15] [6216,6224,6280,6288],
  .image [0,1,2,3,5,4,6,7,8,9,10,11,12,13,14,15] [6224,6288,9296,9360],
  .image [0,1,2,6,7,8,3,4,5,10,9,11,12,14,13,15] [6240,6304,9288,9296,9312,9352,9360,9376],
  .image [0,1,2,3,5,4,6,7,8,9,10,11,12,13,14,15] [6416,16976,17040,17168],
  .image [0,1,2,3,4,5,6,8,7,9,10,11,12,13,14,15] [9352,9360,9376],
  .pay ⟨1,[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1],1,1,[]⟩
]
noncomputable def out0 : List Frame := []
theorem check0 : run base page0 [initial] = some out0 := by decide +kernel

noncomputable def pages : List (List Op) := [page0]
theorem certified : Certified base pages :=
  ⟨by decide +kernel, .more check0 (.nil)⟩
end Heavy.AllLow.R_1198
namespace Heavy.AllLow.R_1199
set_option maxHeartbeats 6000000
set_option maxRecDepth 16384
noncomputable def base : List Nat := [32824,33472,37632,44032,52224,61440]

noncomputable def page0 : List Op := [
  .pay ⟨96,[0,0,0,10,10,10,10,10,0,10,23,23,23,23,23,66],30,66,[]⟩
]
noncomputable def out0 : List Frame := []
theorem check0 : run base page0 [initial] = some out0 := by decide +kernel

noncomputable def pages : List (List Op) := [page0]
theorem certified : Certified base pages :=
  ⟨by decide +kernel, .more check0 (.nil)⟩
end Heavy.AllLow.R_1199
namespace Heavy.AllLow.R_1200
set_option maxHeartbeats 6000000
set_option maxRecDepth 16384
noncomputable def base : List Nat := [32824,33600,33664,39936,59392,61440]

noncomputable def page0 : List Op := [
  .pay ⟨133,[0,0,0,15,15,15,9,9,18,18,32,32,32,32,32,88],36,97,[32775]⟩
]
noncomputable def out0 : List Frame := []
theorem check0 : run base page0 [initial] = some out0 := by decide +kernel

noncomputable def pages : List (List Op) := [page0]
theorem certified : Certified base pages :=
  ⟨by decide +kernel, .more check0 (.nil)⟩
end Heavy.AllLow.R_1200
namespace Heavy.AllLow.R_1201
set_option maxHeartbeats 6000000
set_option maxRecDepth 16384
noncomputable def base : List Nat := [32824,34560,35968,37440,59392,61440]

noncomputable def page0 : List Op := [
  .enter 32838,
  .pay ⟨37,[0,6,6,6,6,6,6,6,6,6,12,6,7,7,7,19],6,31,[]⟩,
  .image [0,1,2,3,4,5,7,6,8,10,9,12,11,13,14,15] [32838],
  .image [1,0,2,3,4,5,6,7,8,9,10,11,12,13,14,15] [32838,32902],
  .image [0,2,1,3,4,5,6,7,8,9,10,11,12,13,14,15] [32837,32901],
  .enter 6416,
  .pay ⟨208,[0,0,0,22,55,22,18,18,51,36,36,51,51,51,51,109],48,160,[]⟩,
  .image [0,1,2,4,3,5,6,7,8,9,10,11,12,13,14,15] [6416],
  .image [0,1,2,3,5,4,6,7,8,9,10,11,12,13,14,15] [6416],
  .enter 17032,
  .pay ⟨78,[0,0,0,20,9,9,11,20,9,20,20,20,11,11,20,40],18,60,[]⟩,
  .image [0,1,2,4,3,5,6,7,8,9,10,11,12,13,14,15] [17032],
  .image [0,1,2,3,4,5,6,7,8,9,10,11,12,14,13,15] [17032,17040],
  .image [0,1,2,3,4,5,7,6,8,10,9,12,11,13,14,15] [8840,8848,17032,17040],
  .image [0,1,2,3,5,4,6,7,8,9,10,11,12,13,14,15] [8848,9296,17040,17488],
  .pay ⟨47,[0,0,0,6,6,6,3,3,6,9,9,6,14,14,14,29],15,35,[32775]⟩
]
noncomputable def out0 : List Frame := []
theorem check0 : run base page0 [initial] = some out0 := by decide +kernel

noncomputable def pages : List (List Op) := [page0]
theorem certified : Certified base pages :=
  ⟨by decide +kernel, .more check0 (.nil)⟩
end Heavy.AllLow.R_1201
namespace Heavy.AllLow.R_1202
set_option maxHeartbeats 6000000
set_option maxRecDepth 16384
noncomputable def base : List Nat := [32824,34560,37056,43520,52224,61440]

noncomputable def page0 : List Op := [
  .pay ⟨17,[0,0,0,2,2,2,0,0,0,3,3,3,6,6,6,11],6,11,[]⟩
]
noncomputable def out0 : List Frame := []
theorem check0 : run base page0 [initial] = some out0 := by decide +kernel

noncomputable def pages : List (List Op) := [page0]
theorem certified : Certified base pages :=
  ⟨by decide +kernel, .more check0 (.nil)⟩
end Heavy.AllLow.R_1202
namespace Heavy.AllLow.R_1203
set_option maxHeartbeats 6000000
set_option maxRecDepth 16384
noncomputable def base : List Nat := [32824,35584,37952,41600,52224,61440]

noncomputable def page0 : List Op := [
  .pay ⟨33,[0,0,0,4,4,4,1,1,1,2,8,9,8,9,15,21],11,22,[32775]⟩
]
noncomputable def out0 : List Frame := []
theorem check0 : run base page0 [initial] = some out0 := by decide +kernel

noncomputable def pages : List (List Op) := [page0]
theorem certified : Certified base pages :=
  ⟨by decide +kernel, .more check0 (.nil)⟩
end Heavy.AllLow.R_1203
namespace Heavy.AllLow.R_1204
set_option maxHeartbeats 6000000
set_option maxRecDepth 16384
noncomputable def base : List Nat := [32844,32880,34432,34560,59392,61440]

noncomputable def page0 : List Op := [
  .enter 32779,
  .pay ⟨108,[13,13,13,26,14,14,27,13,13,26,26,13,13,26,26,53],16,92,[]⟩,
  .image [0,1,3,2,4,5,6,7,8,9,10,11,12,13,14,15] [32779],
  .image [0,1,4,5,2,3,6,7,8,9,10,11,12,13,14,15] [32775,32779],
  .enter 33027,
  .pay ⟨23,[3,3,3,3,3,3,6,3,5,5,5,3,3,6,6,11],3,20,[]⟩,
  .image [0,1,2,3,4,5,6,11,12,13,14,7,8,9,10,15] [33027],
  .image [0,1,2,3,4,5,6,8,7,9,10,12,11,13,14,15] [33027,36867],
  .pay ⟨38,[0,0,5,5,5,5,10,5,5,10,10,5,5,10,10,20],8,30,[]⟩
]
noncomputable def out0 : List Frame := []
theorem check0 : run base page0 [initial] = some out0 := by decide +kernel

noncomputable def pages : List (List Op) := [page0]
theorem certified : Certified base pages :=
  ⟨by decide +kernel, .more check0 (.nil)⟩
end Heavy.AllLow.R_1204
namespace Heavy.AllLow.R_1205
set_option maxHeartbeats 6000000
set_option maxRecDepth 16384
noncomputable def base : List Nat := [32844,32880,35456,41728,52224,61440]

noncomputable def page0 : List Op := [
  .enter 32775,
  .pay ⟨108,[13,13,26,13,14,14,27,13,13,26,13,26,13,26,26,53],16,92,[]⟩,
  .image [0,1,3,2,4,5,6,7,8,9,10,11,12,13,14,15] [32775],
  .image [0,1,4,5,2,3,6,7,8,9,10,11,12,13,14,15] [32775,32779],
  .enter 33795,
  .pay ⟨23,[3,3,3,3,3,3,6,3,3,6,5,5,3,6,5,11],3,20,[]⟩,
  .image [0,1,2,3,4,5,6,7,10,11,8,9,12,14,13,15] [33795],
  .image [0,1,2,3,4,5,6,8,7,9,12,13,10,11,14,15] [33027,33795],
  .pay ⟨38,[0,0,5,5,5,5,10,5,5,10,5,10,5,10,10,20],8,30,[]⟩
]
noncomputable def out0 : List Frame := []
theorem check0 : run base page0 [initial] = some out0 := by decide +kernel

noncomputable def pages : List (List Op) := [page0]
theorem certified : Certified base pages :=
  ⟨by decide +kernel, .more check0 (.nil)⟩
end Heavy.AllLow.R_1205
namespace Heavy.AllLow.R_1206
set_option maxHeartbeats 6000000
set_option maxRecDepth 16384
noncomputable def base : List Nat := [32872,32880,34432,34560,59392,61440]

noncomputable def page0 : List Op := [
  .enter 32775,
  .pay ⟨41,[5,5,5,5,5,10,10,5,5,10,10,5,5,10,10,20],6,35,[]⟩,
  .pay ⟨42,[0,0,0,5,5,10,10,5,5,10,10,5,5,10,10,25],12,30,[]⟩
]
noncomputable def out0 : List Frame := []
theorem check0 : run base page0 [initial] = some out0 := by decide +kernel

noncomputable def pages : List (List Op) := [page0]
theorem certified : Certified base pages :=
  ⟨by decide +kernel, .more check0 (.nil)⟩
end Heavy.AllLow.R_1206
namespace Heavy.AllLow.R_1207
set_option maxHeartbeats 6000000
set_option maxRecDepth 16384
noncomputable def base : List Nat := [32872,32880,35456,41728,52224,61440]

noncomputable def page0 : List Op := [
  .enter 32775,
  .pay ⟨41,[5,5,5,5,5,10,10,5,5,10,5,10,5,10,10,20],6,35,[]⟩,
  .pay ⟨42,[0,0,0,5,5,10,10,5,5,10,5,10,5,10,10,25],12,30,[]⟩
]
noncomputable def out0 : List Frame := []
theorem check0 : run base page0 [initial] = some out0 := by decide +kernel

noncomputable def pages : List (List Op) := [page0]
theorem certified : Certified base pages :=
  ⟨by decide +kernel, .more check0 (.nil)⟩
end Heavy.AllLow.R_1207
namespace Heavy.AllLow.R_1208
set_option maxHeartbeats 6000000
set_option maxRecDepth 16384
noncomputable def base : List Nat := [32902,32920,32992,49920,52224,61440]

noncomputable def page0 : List Op := [
  .pay ⟨66,[9,11,11,11,11,11,11,24,11,11,11,11,11,11,24,26],0,57,[]⟩
]
noncomputable def out0 : List Frame := []
theorem check0 : run base page0 [initial] = some out0 := by decide +kernel

noncomputable def pages : List (List Op) := [page0]
theorem certified : Certified base pages :=
  ⟨by decide +kernel, .more check0 (.nil)⟩
end Heavy.AllLow.R_1208
namespace Heavy.AllLow.R_1209
set_option maxHeartbeats 6000000
set_option maxRecDepth 16384
noncomputable def base : List Nat := [32920,32992,36352,38144,59392,61440]

noncomputable def page0 : List Op := [
  .pay ⟨61,[0,0,0,6,6,6,6,12,6,6,12,6,25,19,19,37],18,43,[32775]⟩
]
noncomputable def out0 : List Frame := []
theorem check0 : run base page0 [initial] = some out0 := by decide +kernel

noncomputable def pages : List (List Op) := [page0]
theorem certified : Certified base pages :=
  ⟨by decide +kernel, .more check0 (.nil)⟩
end Heavy.AllLow.R_1209
namespace Heavy.AllLow.R_1210
set_option maxHeartbeats 6000000
set_option maxRecDepth 16384
noncomputable def base : List Nat := [32936,33072,33216,43520,52224,61440]

noncomputable def page0 : List Op := [
  .enter 6240,
  .pay ⟨67,[0,0,0,10,10,20,10,10,10,10,10,20,10,10,10,40],17,50,[]⟩,
  .image [0,1,2,3,4,5,6,7,8,9,12,13,10,11,14,15] [6240],
  .image [0,1,2,3,6,7,4,5,8,9,10,11,12,13,14,15] [6240,9312],
  .image [0,1,2,4,3,5,6,8,7,10,9,11,12,14,13,15] [6288,9312,9360],
  .image [0,1,2,3,4,5,6,7,8,10,9,11,12,14,13,15] [9360,17160],
  .pay ⟨93,[0,0,0,10,10,20,10,20,20,10,10,20,10,20,20,60],33,70,[32775]⟩
]
noncomputable def out0 : List Frame := []
theorem check0 : run base page0 [initial] = some out0 := by decide +kernel

noncomputable def pages : List (List Op) := [page0]
theorem certified : Certified base pages :=
  ⟨by decide +kernel, .more check0 (.nil)⟩
end Heavy.AllLow.R_1210
namespace Heavy.AllLow.R_1211
set_option maxHeartbeats 6000000
set_option maxRecDepth 16384
noncomputable def base : List Nat := [32936,33984,36352,41008,51456,61440]

noncomputable def page0 : List Op := [
  .enter 32775,
  .pay ⟨41,[5,5,5,5,5,10,5,10,5,5,10,10,5,10,10,20],6,35,[]⟩,
  .pay ⟨42,[0,0,0,5,5,10,5,10,5,5,10,10,5,10,10,25],12,30,[]⟩
]
noncomputable def out0 : List Frame := []
theorem check0 : run base page0 [initial] = some out0 := by decide +kernel

noncomputable def pages : List (List Op) := [page0]
theorem certified : Certified base pages :=
  ⟨by decide +kernel, .more check0 (.nil)⟩
end Heavy.AllLow.R_1211
namespace Heavy.AllLow.R_1212
set_option maxHeartbeats 6000000
set_option maxRecDepth 16384
noncomputable def base : List Nat := [33036,33072,33216,43520,52224,61440]

noncomputable def page0 : List Op := [
  .pay ⟨42,[0,0,5,5,5,5,5,5,15,5,5,10,5,10,10,25],12,30,[]⟩
]
noncomputable def out0 : List Frame := []
theorem check0 : run base page0 [initial] = some out0 := by decide +kernel

noncomputable def pages : List (List Op) := [page0]
theorem certified : Certified base pages :=
  ⟨by decide +kernel, .more check0 (.nil)⟩
end Heavy.AllLow.R_1212
namespace Heavy.AllLow.R_1213
set_option maxHeartbeats 6000000
set_option maxRecDepth 16384
noncomputable def base : List Nat := [33072,33216,34828,45568,52224,61440]

noncomputable def page0 : List Op := [
  .enter 33283,
  .pay ⟨23,[3,3,3,3,3,3,3,3,6,3,3,6,5,5,8,11],3,20,[]⟩,
  .pay ⟨61,[0,0,6,6,6,6,6,6,12,0,6,12,19,19,25,37],18,43,[]⟩
]
noncomputable def out0 : List Frame := []
theorem check0 : run base page0 [initial] = some out0 := by decide +kernel

noncomputable def pages : List (List Op) := [page0]
theorem certified : Certified base pages :=
  ⟨by decide +kernel, .more check0 (.nil)⟩
end Heavy.AllLow.R_1213
namespace Heavy.AllLow.R_1214
set_option maxHeartbeats 6000000
set_option maxRecDepth 16384
noncomputable def base : List Nat := [33120,33816,36352,37248,59392,61440]

noncomputable def page0 : List Op := [
  .pay ⟨61,[0,0,0,6,6,6,6,6,12,6,12,6,25,19,19,37],18,43,[32775]⟩
]
noncomputable def out0 : List Frame := []
theorem check0 : run base page0 [initial] = some out0 := by decide +kernel

noncomputable def pages : List (List Op) := [page0]
theorem certified : Certified base pages :=
  ⟨by decide +kernel, .more check0 (.nil)⟩
end Heavy.AllLow.R_1214
namespace Heavy.AllLow.R_1215
set_option maxHeartbeats 6000000
set_option maxRecDepth 16384
noncomputable def base : List Nat := [33292,35008,41008,49920,52224,61440]

noncomputable def page0 : List Op := [
  .pay ⟨48,[0,0,4,4,4,4,4,4,7,11,7,11,7,11,21,29],15,33,[]⟩
]
noncomputable def out0 : List Frame := []
theorem check0 : run base page0 [initial] = some out0 := by decide +kernel

noncomputable def pages : List (List Op) := [page0]
theorem certified : Certified base pages :=
  ⟨by decide +kernel, .more check0 (.nil)⟩
end Heavy.AllLow.R_1215
namespace Heavy.AllLow.R_1216
set_option maxHeartbeats 6000000
set_option maxRecDepth 16384
noncomputable def base : List Nat := [33304,34176,36960,43520,52224,61440]

noncomputable def page0 : List Op := [
  .pay ⟨55,[0,0,0,2,2,2,2,2,2,17,17,15,17,15,15,34],19,36,[32775]⟩
]
noncomputable def out0 : List Frame := []
theorem check0 : run base page0 [initial] = some out0 := by decide +kernel

noncomputable def pages : List (List Op) := [page0]
theorem certified : Certified base pages :=
  ⟨by decide +kernel, .more check0 (.nil)⟩
end Heavy.AllLow.R_1216
namespace Heavy.AllLow.R_1217
set_option maxHeartbeats 6000000
set_option maxRecDepth 16384
noncomputable def base : List Nat := [33376,33664,34840,40966,52224,61440]

noncomputable def page0 : List Op := [
  .pay ⟨37,[0,5,5,5,5,5,5,5,5,10,5,10,5,10,10,20],7,30,[]⟩
]
noncomputable def out0 : List Frame := []
theorem check0 : run base page0 [initial] = some out0 := by decide +kernel

noncomputable def pages : List (List Op) := [page0]
theorem certified : Certified base pages :=
  ⟨by decide +kernel, .more check0 (.nil)⟩
end Heavy.AllLow.R_1217
namespace Heavy.AllLow.R_1218
set_option maxHeartbeats 6000000
set_option maxRecDepth 16384
noncomputable def base : List Nat := [33472,34864,36876,41728,52224,61440]

noncomputable def page0 : List Op := [
  .enter 32775,
  .pay ⟨23,[3,3,6,3,3,3,3,3,3,6,3,6,5,5,5,11],3,20,[]⟩,
  .image [0,1,3,2,4,5,6,7,8,9,10,11,12,13,14,15] [32775],
  .pay ⟨61,[0,0,3,3,6,6,6,6,6,12,6,12,19,22,22,37],18,43,[]⟩
]
noncomputable def out0 : List Frame := []
theorem check0 : run base page0 [initial] = some out0 := by decide +kernel

noncomputable def pages : List (List Op) := [page0]
theorem certified : Certified base pages :=
  ⟨by decide +kernel, .more check0 (.nil)⟩
end Heavy.AllLow.R_1218
namespace Heavy.AllLow.R_1219
set_option maxHeartbeats 6000000
set_option maxRecDepth 16384
noncomputable def base : List Nat := [33600,33664,34864,40972,52224,61440]

noncomputable def page0 : List Op := [
  .enter 32779,
  .pay ⟨108,[13,13,13,26,14,14,13,13,26,26,13,27,13,26,26,53],16,92,[]⟩,
  .image [0,1,3,2,4,5,6,7,8,9,10,11,12,13,14,15] [32779],
  .image [0,1,4,5,2,3,6,7,8,9,12,13,10,11,14,15] [32775,32779],
  .enter 36867,
  .pay ⟨39,[4,4,4,4,5,5,4,4,8,8,4,9,11,11,11,20],7,32,[]⟩,
  .image [0,1,4,5,2,3,6,7,8,9,12,13,10,11,14,15] [36867],
  .pay ⟨9,[0,0,1,1,1,1,1,2,3,3,1,2,1,2,2,5],2,7,[32835]⟩
]
noncomputable def out0 : List Frame := []
theorem check0 : run base page0 [initial] = some out0 := by decide +kernel

noncomputable def pages : List (List Op) := [page0]
theorem certified : Certified base pages :=
  ⟨by decide +kernel, .more check0 (.nil)⟩
end Heavy.AllLow.R_1219
namespace Heavy.AllLow.R_1220
set_option maxHeartbeats 6000000
set_option maxRecDepth 16384
noncomputable def base : List Nat := [33798,35200,36352,40984,49248,61440]

noncomputable def page0 : List Op := [
  .pay ⟨37,[0,5,5,5,5,5,5,5,5,5,10,10,5,10,10,20],7,30,[]⟩
]
noncomputable def out0 : List Frame := []
theorem check0 : run base page0 [initial] = some out0 := by decide +kernel

noncomputable def pages : List (List Op) := [page0]
theorem certified : Certified base pages :=
  ⟨by decide +kernel, .more check0 (.nil)⟩
end Heavy.AllLow.R_1220
namespace Heavy.AllLow.R_1221
set_option maxHeartbeats 6000000
set_option maxRecDepth 16384
noncomputable def base : List Nat := [33840,35008,36352,36876,57600,61440]

noncomputable def page0 : List Op := [
  .pay ⟨50,[0,0,1,1,1,1,1,1,0,15,16,16,16,15,15,32],17,33,[33027]⟩
]
noncomputable def out0 : List Frame := []
theorem check0 : run base page0 [initial] = some out0 := by decide +kernel

noncomputable def pages : List (List Op) := [page0]
theorem certified : Certified base pages :=
  ⟨by decide +kernel, .more check0 (.nil)⟩
end Heavy.AllLow.R_1221
namespace Heavy.AllLow.R_1222
set_option maxHeartbeats 6000000
set_option maxRecDepth 16384
noncomputable def base : List Nat := [33840,35200,36352,40972,49472,61440]

noncomputable def page0 : List Op := [
  .enter 32835,
  .pay ⟨23,[3,3,3,3,3,3,5,3,5,3,6,6,3,6,5,11],3,20,[]⟩,
  .image [0,1,4,5,2,3,7,6,8,12,13,14,9,10,11,15] [32835],
  .enter 32803,
  .pay ⟨108,[13,13,14,14,13,26,13,13,26,13,26,26,13,27,26,53],16,92,[]⟩,
  .image [0,1,2,3,5,4,6,7,8,9,10,11,12,13,14,15] [32803],
  .image [0,1,4,5,2,3,7,6,8,12,13,14,9,10,11,15] [32787,32803],
  .pay ⟨53,[0,0,5,5,5,5,5,5,10,10,15,15,10,15,15,30],13,40,[]⟩
]
noncomputable def out0 : List Frame := []
theorem check0 : run base page0 [initial] = some out0 := by decide +kernel

noncomputable def pages : List (List Op) := [page0]
theorem certified : Certified base pages :=
  ⟨by decide +kernel, .more check0 (.nil)⟩
end Heavy.AllLow.R_1222
namespace Heavy.AllLow.R_1223
set_option maxHeartbeats 6000000
set_option maxRecDepth 16384
noncomputable def base : List Nat := [33984,34560,34864,36876,59392,61440]

noncomputable def page0 : List Op := [
  .enter 32803,
  .pay ⟨23,[3,3,3,3,3,6,3,3,3,3,6,3,8,5,5,11],3,20,[]⟩,
  .image [0,1,2,3,5,4,6,7,8,9,10,11,12,13,14,15] [32803],
  .image [0,1,4,5,2,3,6,7,8,9,10,12,11,13,14,15] [32787,32803],
  .pay ⟨142,[0,0,7,7,13,13,14,14,14,14,28,30,42,52,52,86],42,100,[]⟩
]
noncomputable def out0 : List Frame := []
theorem check0 : run base page0 [initial] = some out0 := by decide +kernel

noncomputable def pages : List (List Op) := [page0]
theorem certified : Certified base pages :=
  ⟨by decide +kernel, .more check0 (.nil)⟩
end Heavy.AllLow.R_1223
namespace Heavy.AllLow.R_1224
set_option maxHeartbeats 6000000
set_option maxRecDepth 16384
noncomputable def base : List Nat := [34112,35200,36352,40972,49200,61440]

noncomputable def page0 : List Op := [
  .enter 32775,
  .pay ⟨23,[3,3,6,3,3,3,3,3,5,3,5,5,3,6,6,11],3,20,[]⟩,
  .image [0,1,3,2,4,5,6,7,8,9,10,11,12,13,14,15] [32775],
  .image [0,1,4,5,2,3,6,7,8,9,10,11,12,14,13,15] [32775,32779],
  .pay ⟨77,[0,0,5,5,5,5,10,10,20,10,20,20,16,21,21,46],21,56,[]⟩
]
noncomputable def out0 : List Frame := []
theorem check0 : run base page0 [initial] = some out0 := by decide +kernel

noncomputable def pages : List (List Op) := [page0]
theorem certified : Certified base pages :=
  ⟨by decide +kernel, .more check0 (.nil)⟩
end Heavy.AllLow.R_1224
namespace Heavy.AllLow.R_1225
set_option maxHeartbeats 6000000
set_option maxRecDepth 16384
noncomputable def base : List Nat := [34912,35200,36352,40966,49176,61440]

noncomputable def page0 : List Op := [
  .pay ⟨38,[0,5,5,5,5,5,5,5,5,5,5,15,5,10,10,20],8,30,[]⟩
]
noncomputable def out0 : List Frame := []
theorem check0 : run base page0 [initial] = some out0 := by decide +kernel

noncomputable def pages : List (List Op) := [page0]
theorem certified : Certified base pages :=
  ⟨by decide +kernel, .more check0 (.nil)⟩
end Heavy.AllLow.R_1225
