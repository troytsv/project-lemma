module

public import Lemma040.Route

@[expose] public section

namespace Heavy.AllLow.R_254
set_option maxHeartbeats 6000000
set_option maxRecDepth 16384
noncomputable def base : List Nat := [6336,11008,16784,33440,52224,61440]

noncomputable def page0 : List Op := [
  .enter 6192,
  .pay ⟨29,[0,0,0,0,7,7,2,9,7,7,2,9,9,7,9,9],4,25,[]⟩,
  .enter 16968,
  .enter 24708,
  .pay ⟨18,[0,0,3,0,1,2,3,6,4,5,3,6,3,6,7,5],3,15,[]⟩,
  .image [0,2,1,3,4,5,6,7,8,9,10,11,12,13,14,15] [24708],
  .image [1,0,2,3,4,5,6,7,8,9,10,11,12,13,14,15] [24706],
  .bundle [16961,16962,16964,33089,33090,33092] 16961 ⟨29,[3,3,3,3,4,4,6,8,7,7,9,9,6,6,10,10],0,26,[]⟩,
  .enter 18468,
  .pay ⟨103,[0,0,9,9,11,14,21,28,23,26,21,33,21,21,41,35],15,88,[]⟩,
  .image [0,2,1,3,4,5,6,7,8,9,10,11,12,13,14,15] [18468],
  .image [1,0,2,3,4,5,6,7,8,9,10,11,12,13,14,15] [18466],
  .enter 20996,
  .pay ⟨496,[0,0,83,24,48,61,73,134,110,145,97,157,132,84,204,156],74,422,[]⟩,
  .image [0,2,1,3,4,5,6,7,8,9,10,11,12,13,14,15] [20996],
  .image [1,0,2,3,4,5,6,7,8,9,10,11,12,13,14,15] [20994],
  .bundle [9352,5648] 9352 ⟨32,[0,0,0,6,6,3,7,10,7,10,6,8,7,7,12,9],3,29,[]⟩,
  .enter 24672,
  .pay ⟨704,[0,0,0,74,39,132,142,237,173,173,84,183,142,175,255,255],134,609,[10768]⟩,
  .pay ⟨605,[0,0,0,45,69,53,114,170,138,146,159,207,114,114,228,236],117,533,[28704]⟩,
  .image [0,1,3,2,4,5,6,7,8,9,10,11,12,13,14,15] [16968],
  .image [0,1,2,3,5,4,6,7,9,8,10,11,12,13,15,14] [16964,16968],
  .image [0,2,1,3,4,5,6,7,8,9,10,11,12,13,14,15] [16964,33092],
  .image [1,0,2,3,4,5,6,7,8,9,10,11,12,13,14,15] [16962,33090],
  .enter 9346,
  .pay ⟨85,[0,11,0,0,11,11,17,28,23,23,23,29,17,23,23,23],11,74,[]⟩,
  .image [1,0,2,3,4,5,6,7,8,9,10,11,12,13,14,15] [9346],
  .image [0,2,1,3,4,5,6,7,8,9,10,11,12,13,14,15] [9346],
  .image [0,1,3,2,4,5,6,7,8,9,10,11,12,13,14,15] [9348],
  .enter 16736,
  .pay ⟨30,[0,0,0,0,2,8,8,8,9,7,2,8,8,8,11,9],4,26,[]⟩,
  .enter 18466,
  .enter 10288,
  .pay ⟨169,[0,0,0,0,34,34,28,57,34,34,51,62,28,39,51,51],22,147,[]⟩,
  .enter 20996,
  .pay ⟨486,[0,36,75,0,38,75,57,134,108,145,93,163,132,70,206,132],78,408,[]⟩,
  .image [2,1,0,3,4,5,6,7,8,9,10,11,12,13,14,15] [20996],
  .image [0,1,3,2,4,5,6,7,8,9,10,11,12,13,14,15] [20996],
  .enter 34833,
  .pay ⟨21,[2,2,0,0,3,3,4,6,5,5,4,8,4,4,7,7],3,18,[]⟩,
  .image [2,1,0,3,4,5,6,7,8,9,10,11,12,13,14,15] [34833],
  .image [0,1,3,2,4,5,6,7,8,9,10,11,12,13,14,15] [34836],
  .pay ⟨137,[0,13,0,0,9,22,22,40,31,31,35,57,22,22,57,44],27,119,[5408,37122]⟩,
  .image [1,0,2,3,4,5,6,7,8,9,10,11,12,13,14,15] [18466],
  .image [0,1,2,3,5,4,6,7,9,8,10,11,12,13,15,14] [18465,18466],
  .image [0,2,1,3,4,5,6,7,8,9,10,11,12,13,14,15] [18466,34834],
  .image [0,1,3,2,4,5,6,7,8,9,10,11,12,13,14,15] [18468,34836],
  .enter 10288,
  .pay ⟨169,[0,0,0,0,34,34,28,57,34,34,51,62,28,39,51,51],22,147,[]⟩,
  .enter 5648,
  .pay ⟨35,[0,0,0,0,5,2,4,10,8,12,9,12,9,9,12,11],7,28,[]⟩,
  .image [0,1,2,3,5,4,6,7,9,8,10,11,12,13,15,14] [5648],
  .enter 37124,
  .pay ⟨58,[0,0,6,0,6,4,9,19,15,13,9,18,18,12,18,22],12,49,[]⟩,
  .image [0,2,1,3,4,5,6,7,8,9,10,11,12,13,14,15] [37124],
  .image [0,1,2,3,5,4,6,7,9,8,10,11,12,13,15,14] [37122,37124],
  .image [1,0,2,3,4,5,6,7,8,9,10,11,12,13,14,15] [20994,37122],
  .image [0,1,3,2,4,5,6,7,8,9,10,11,12,13,14,15] [20996,37124],
  .pay ⟨9,[0,0,0,0,1,1,2,3,2,2,2,3,2,2,3,3],2,8,[]⟩
]
noncomputable def out0 : List Frame := []
theorem check0 : run base page0 [initial] = some out0 := by decide +kernel

noncomputable def pages : List (List Op) := [page0]
theorem certified : Certified base pages :=
  ⟨by decide +kernel, .more check0 (.nil)⟩
end Heavy.AllLow.R_254
namespace Heavy.AllLow.R_255
set_option maxHeartbeats 6000000
set_option maxRecDepth 16384
noncomputable def base : List Nat := [6336,11008,33104,33440,52224,61440]

noncomputable def page0 : List Op := [
  .pay ⟨269,[0,0,0,0,34,34,58,58,58,58,78,102,51,51,105,119],48,221,[]⟩
]
noncomputable def out0 : List Frame := []
theorem check0 : run base page0 [initial] = some out0 := by decide +kernel

noncomputable def pages : List (List Op) := [page0]
theorem certified : Certified base pages :=
  ⟨by decide +kernel, .more check0 (.nil)⟩
end Heavy.AllLow.R_255
namespace Heavy.AllLow.R_256
set_option maxHeartbeats 6000000
set_option maxRecDepth 16384
noncomputable def base : List Nat := [6336,11392,21120,36352,51456,61440]

noncomputable def page0 : List Op := [
  .pay ⟨126,[0,0,0,0,0,0,30,33,30,29,30,60,32,3,32,59],34,92,[]⟩
]
noncomputable def out0 : List Frame := []
theorem check0 : run base page0 [initial] = some out0 := by decide +kernel

noncomputable def pages : List (List Op) := [page0]
theorem certified : Certified base pages :=
  ⟨by decide +kernel, .more check0 (.nil)⟩
end Heavy.AllLow.R_256
namespace Heavy.AllLow.R_257
set_option maxHeartbeats 6000000
set_option maxRecDepth 16384
noncomputable def base : List Nat := [6336,11520,17280,45568,52224,61440]

noncomputable def page0 : List Op := [
  .pay ⟨38,[0,0,0,0,0,0,9,9,9,9,11,11,11,11,11,13],7,31,[]⟩
]
noncomputable def out0 : List Frame := []
theorem check0 : run base page0 [initial] = some out0 := by decide +kernel

noncomputable def pages : List (List Op) := [page0]
theorem certified : Certified base pages :=
  ⟨by decide +kernel, .more check0 (.nil)⟩
end Heavy.AllLow.R_257
namespace Heavy.AllLow.R_258
set_option maxHeartbeats 6000000
set_option maxRecDepth 16384
noncomputable def base : List Nat := [6336,11520,21248,43520,52224,61440]

noncomputable def page0 : List Op := [
  .pay ⟨38,[0,0,0,0,0,0,5,5,6,5,9,14,14,9,14,17],10,28,[]⟩
]
noncomputable def out0 : List Frame := []
theorem check0 : run base page0 [initial] = some out0 := by decide +kernel

noncomputable def pages : List (List Op) := [page0]
theorem certified : Certified base pages :=
  ⟨by decide +kernel, .more check0 (.nil)⟩
end Heavy.AllLow.R_258
namespace Heavy.AllLow.R_259
set_option maxHeartbeats 6000000
set_option maxRecDepth 16384
noncomputable def base : List Nat := [6336,11520,33184,45568,52224,61440]

noncomputable def page0 : List Op := [
  .pay ⟨98,[0,0,0,0,0,10,10,17,34,0,30,37,34,27,30,37],24,74,[]⟩
]
noncomputable def out0 : List Frame := []
theorem check0 : run base page0 [initial] = some out0 := by decide +kernel

noncomputable def pages : List (List Op) := [page0]
theorem certified : Certified base pages :=
  ⟨by decide +kernel, .more check0 (.nil)⟩
end Heavy.AllLow.R_259
namespace Heavy.AllLow.R_260
set_option maxHeartbeats 6000000
set_option maxRecDepth 16384
noncomputable def base : List Nat := [6336,11776,17056,37632,52224,61440]

noncomputable def page0 : List Op := [
  .pay ⟨56,[0,0,0,0,0,9,8,11,3,15,18,20,17,12,21,21],12,44,[]⟩
]
noncomputable def out0 : List Frame := []
theorem check0 : run base page0 [initial] = some out0 := by decide +kernel

noncomputable def pages : List (List Op) := [page0]
theorem certified : Certified base pages :=
  ⟨by decide +kernel, .more check0 (.nil)⟩
end Heavy.AllLow.R_260
namespace Heavy.AllLow.R_261
set_option maxHeartbeats 6000000
set_option maxRecDepth 16384
noncomputable def base : List Nat := [6336,11776,24960,37632,52224,61440]

noncomputable def page0 : List Op := [
  .pay ⟨18,[0,0,0,0,0,0,5,5,5,5,5,5,5,5,5,5],3,15,[]⟩
]
noncomputable def out0 : List Frame := []
theorem check0 : run base page0 [initial] = some out0 := by decide +kernel

noncomputable def pages : List (List Op) := [page0]
theorem certified : Certified base pages :=
  ⟨by decide +kernel, .more check0 (.nil)⟩
end Heavy.AllLow.R_261
namespace Heavy.AllLow.R_262
set_option maxHeartbeats 6000000
set_option maxRecDepth 16384
noncomputable def base : List Nat := [6336,13056,36352,42112,51456,61440]

noncomputable def page0 : List Op := [
  .pay ⟨22,[0,0,0,0,0,0,1,4,6,6,3,10,7,6,6,9],6,16,[]⟩
]
noncomputable def out0 : List Frame := []
theorem check0 : run base page0 [initial] = some out0 := by decide +kernel

noncomputable def pages : List (List Op) := [page0]
theorem certified : Certified base pages :=
  ⟨by decide +kernel, .more check0 (.nil)⟩
end Heavy.AllLow.R_262
namespace Heavy.AllLow.R_263
set_option maxHeartbeats 6000000
set_option maxRecDepth 16384
noncomputable def base : List Nat := [6336,13568,17280,43520,52224,61440]

noncomputable def page0 : List Op := [
  .pay ⟨22,[0,0,0,0,0,0,5,5,6,5,6,6,7,7,6,7],4,18,[]⟩
]
noncomputable def out0 : List Frame := []
theorem check0 : run base page0 [initial] = some out0 := by decide +kernel

noncomputable def pages : List (List Op) := [page0]
theorem certified : Certified base pages :=
  ⟨by decide +kernel, .more check0 (.nil)⟩
end Heavy.AllLow.R_263
namespace Heavy.AllLow.R_264
set_option maxHeartbeats 6000000
set_option maxRecDepth 16384
noncomputable def base : List Nat := [6336,13568,33184,43520,52224,61440]

noncomputable def page0 : List Op := [
  .pay ⟨110,[0,0,0,0,0,20,21,23,23,3,21,24,42,42,39,44],24,86,[]⟩
]
noncomputable def out0 : List Frame := []
theorem check0 : run base page0 [initial] = some out0 := by decide +kernel

noncomputable def pages : List (List Op) := [page0]
theorem certified : Certified base pages :=
  ⟨by decide +kernel, .more check0 (.nil)⟩
end Heavy.AllLow.R_264
namespace Heavy.AllLow.R_265
set_option maxHeartbeats 6000000
set_option maxRecDepth 16384
noncomputable def base : List Nat := [6336,13824,24960,35584,52224,61440]

noncomputable def page0 : List Op := [
  .pay ⟨81,[0,0,0,0,0,0,7,14,7,23,23,30,30,30,30,23],21,60,[]⟩
]
noncomputable def out0 : List Frame := []
theorem check0 : run base page0 [initial] = some out0 := by decide +kernel

noncomputable def pages : List (List Op) := [page0]
theorem certified : Certified base pages :=
  ⟨by decide +kernel, .more check0 (.nil)⟩
end Heavy.AllLow.R_265
namespace Heavy.AllLow.R_266
set_option maxHeartbeats 6000000
set_option maxRecDepth 16384
noncomputable def base : List Nat := [6336,17056,21760,36352,59392,61440]

noncomputable def page0 : List Op := [
  .pay ⟨154,[0,0,0,0,0,18,29,47,18,24,24,53,47,47,65,53],36,118,[]⟩
]
noncomputable def out0 : List Frame := []
theorem check0 : run base page0 [initial] = some out0 := by decide +kernel

noncomputable def pages : List (List Op) := [page0]
theorem certified : Certified base pages :=
  ⟨by decide +kernel, .more check0 (.nil)⟩
end Heavy.AllLow.R_266
namespace Heavy.AllLow.R_267
set_option maxHeartbeats 6000000
set_option maxRecDepth 16384
noncomputable def base : List Nat := [6336,17280,36352,38144,59392,61440]

noncomputable def page0 : List Op := [
  .pay ⟨23,[0,0,0,0,0,0,4,7,3,3,3,7,7,7,10,10],6,17,[]⟩
]
noncomputable def out0 : List Frame := []
theorem check0 : run base page0 [initial] = some out0 := by decide +kernel

noncomputable def pages : List (List Op) := [page0]
theorem certified : Certified base pages :=
  ⟨by decide +kernel, .more check0 (.nil)⟩
end Heavy.AllLow.R_267
namespace Heavy.AllLow.R_268
set_option maxHeartbeats 6000000
set_option maxRecDepth 16384
noncomputable def base : List Nat := [6336,17280,38144,43520,52224,61440]

noncomputable def page0 : List Op := [
  .pay ⟨13,[0,0,0,0,0,0,1,4,3,3,3,4,4,3,3,6],3,10,[]⟩
]
noncomputable def out0 : List Frame := []
theorem check0 : run base page0 [initial] = some out0 := by decide +kernel

noncomputable def pages : List (List Op) := [page0]
theorem certified : Certified base pages :=
  ⟨by decide +kernel, .more check0 (.nil)⟩
end Heavy.AllLow.R_268
namespace Heavy.AllLow.R_269
set_option maxHeartbeats 6000000
set_option maxRecDepth 16384
noncomputable def base : List Nat := [6336,17568,36352,38144,59392,61440]

noncomputable def page0 : List Op := [
  .pay ⟨48,[0,0,0,0,0,4,13,17,3,3,10,16,16,13,17,19],12,36,[]⟩
]
noncomputable def out0 : List Frame := []
theorem check0 : run base page0 [initial] = some out0 := by decide +kernel

noncomputable def pages : List (List Op) := [page0]
theorem certified : Certified base pages :=
  ⟨by decide +kernel, .more check0 (.nil)⟩
end Heavy.AllLow.R_269
namespace Heavy.AllLow.R_270
set_option maxHeartbeats 6000000
set_option maxRecDepth 16384
noncomputable def base : List Nat := [6336,17600,36352,38144,59392,61440]

noncomputable def page0 : List Op := [
  .pay ⟨240,[0,0,0,0,0,0,54,54,15,29,44,73,59,78,88,122],64,176,[]⟩
]
noncomputable def out0 : List Frame := []
theorem check0 : run base page0 [initial] = some out0 := by decide +kernel

noncomputable def pages : List (List Op) := [page0]
theorem certified : Certified base pages :=
  ⟨by decide +kernel, .more check0 (.nil)⟩
end Heavy.AllLow.R_270
namespace Heavy.AllLow.R_271
set_option maxHeartbeats 6000000
set_option maxRecDepth 16384
noncomputable def base : List Nat := [6336,19712,25216,36352,41280,61440]

noncomputable def page0 : List Op := [
  .pay ⟨91,[0,0,0,0,0,0,16,16,27,27,27,43,16,27,27,27],21,70,[]⟩
]
noncomputable def out0 : List Frame := []
theorem check0 : run base page0 [initial] = some out0 := by decide +kernel

noncomputable def pages : List (List Op) := [page0]
theorem certified : Certified base pages :=
  ⟨by decide +kernel, .more check0 (.nil)⟩
end Heavy.AllLow.R_271
namespace Heavy.AllLow.R_272
set_option maxHeartbeats 6000000
set_option maxRecDepth 16384
noncomputable def base : List Nat := [6336,19712,25216,36352,49248,61440]

noncomputable def page0 : List Op := [
  .pay ⟨173,[0,0,0,0,0,18,35,35,51,33,51,68,35,51,69,51],36,137,[]⟩
]
noncomputable def out0 : List Frame := []
theorem check0 : run base page0 [initial] = some out0 := by decide +kernel

noncomputable def pages : List (List Op) := [page0]
theorem certified : Certified base pages :=
  ⟨by decide +kernel, .more check0 (.nil)⟩
end Heavy.AllLow.R_272
namespace Heavy.AllLow.R_273
set_option maxHeartbeats 6000000
set_option maxRecDepth 16384
noncomputable def base : List Nat := [6336,21248,36096,36352,57472,61440]

noncomputable def page0 : List Op := [
  .pay ⟨8,[0,0,0,0,0,0,1,1,2,2,2,3,3,1,3,3],2,6,[]⟩
]
noncomputable def out0 : List Frame := []
theorem check0 : run base page0 [initial] = some out0 := by decide +kernel

noncomputable def pages : List (List Op) := [page0]
theorem certified : Certified base pages :=
  ⟨by decide +kernel, .more check0 (.nil)⟩
end Heavy.AllLow.R_273
namespace Heavy.AllLow.R_274
set_option maxHeartbeats 6000000
set_option maxRecDepth 16384
noncomputable def base : List Nat := [6336,21760,33664,36352,59392,61440]

noncomputable def page0 : List Op := [
  .pay ⟨68,[0,0,0,0,0,0,13,15,12,14,12,15,25,25,25,27],16,52,[]⟩
]
noncomputable def out0 : List Frame := []
theorem check0 : run base page0 [initial] = some out0 := by decide +kernel

noncomputable def pages : List (List Op) := [page0]
theorem certified : Certified base pages :=
  ⟨by decide +kernel, .more check0 (.nil)⟩
end Heavy.AllLow.R_274
namespace Heavy.AllLow.R_275
set_option maxHeartbeats 6000000
set_option maxRecDepth 16384
noncomputable def base : List Nat := [6336,25216,35584,41056,52224,61440]

noncomputable def page0 : List Op := [
  .enter 10246,
  .enter 32914,
  .pay ⟨406,[0,90,45,0,45,22,74,97,38,59,45,135,100,136,114,174],90,316,[]⟩,
  .image [0,2,1,3,4,5,6,7,8,9,10,11,12,13,14,15] [32914],
  .image [0,1,2,4,3,5,6,7,8,9,10,11,12,13,14,15] [32914,32916],
  .image [3,1,2,0,4,5,6,7,8,9,10,11,12,13,14,15] [32906,32908],
  .enter 18472,
  .pay ⟨1025,[0,156,156,105,0,105,188,164,105,153,105,374,299,339,369,393],207,818,[10257]⟩,
  .image [3,1,2,0,4,5,6,7,8,9,10,11,12,13,14,15] [18472],
  .image [0,1,2,4,3,5,6,7,8,9,10,11,12,13,14,15] [18472],
  .bundle [10264,10249,10257] 10264 ⟨67,[9,9,9,9,9,9,15,15,12,12,9,18,19,22,22,25],0,58,[]⟩,
  .enter 16708,
  .pay ⟨636,[0,0,113,0,0,47,160,125,113,117,101,226,125,164,230,265],133,503,[]⟩,
  .image [0,2,1,3,4,5,6,7,8,9,10,11,12,13,14,15] [16708],
  .pay ⟨289,[0,39,39,0,0,5,49,44,21,36,39,104,92,107,102,128],78,216,[9600]⟩,
  .image [1,0,2,3,4,5,6,7,8,9,10,11,12,13,14,15] [10246],
  .image [0,1,3,2,4,5,6,7,8,9,10,11,12,13,14,15] [10245,10246],
  .image [0,2,1,3,4,5,6,7,8,9,10,11,12,13,14,15] [10245,10250],
  .image [0,1,2,4,3,5,6,7,8,9,10,11,12,13,14,15] [10249,10250,10252],
  .image [0,1,3,2,4,5,6,7,8,9,10,11,12,13,14,15] [10260],
  .enter 10500,
  .pay ⟨96,[0,0,14,0,0,1,15,14,14,14,0,28,39,40,39,40],28,68,[]⟩,
  .image [0,2,1,3,4,5,6,7,8,9,10,11,12,13,14,15] [10500],
  .image [1,0,2,3,4,5,6,7,8,9,10,11,12,13,14,15] [10498],
  .image [0,1,3,2,4,5,6,7,8,9,10,11,12,13,14,15] [10500],
  .image [0,1,2,4,3,5,6,7,8,9,10,11,12,13,14,15] [10504],
  .enter 10273,
  .pay ⟨97,[17,0,0,0,0,17,14,14,13,13,3,30,39,42,28,41],25,72,[]⟩,
  .image [1,0,2,3,4,5,6,7,8,9,10,11,12,13,14,15] [10273],
  .image [0,2,1,3,4,5,6,7,8,9,10,11,12,13,14,15] [10274],
  .image [0,1,3,2,4,5,6,7,8,9,10,11,12,13,14,15] [10276],
  .image [0,1,2,4,3,5,6,7,8,9,10,11,12,13,14,15] [10280],
  .enter 33168,
  .pay ⟨14,[0,0,0,0,4,0,3,4,4,3,0,3,4,4,4,7],3,11,[]⟩,
  .image [0,1,2,4,3,5,6,7,8,9,10,11,12,13,14,15] [33168],
  .image [0,1,3,2,4,5,6,7,8,9,10,11,12,13,14,15] [33160],
  .image [0,2,1,3,4,5,6,7,8,9,10,11,12,13,14,15] [33156],
  .image [1,0,2,3,4,5,6,7,8,9,10,11,12,13,14,15] [33154],
  .enter 32905,
  .pay ⟨155,[21,0,0,21,0,3,17,35,21,21,0,35,68,57,54,78],42,113,[]⟩,
  .image [1,0,2,3,4,5,6,7,8,9,10,11,12,13,14,15] [32905],
  .image [0,1,3,2,4,5,6,7,8,9,10,11,12,13,14,15] [32905,32906],
  .image [0,2,1,3,4,5,6,7,8,9,10,11,12,13,14,15] [32901,32906],
  .image [0,1,2,4,3,5,6,7,8,9,10,11,12,13,14,15] [32905,32906,32908],
  .image [0,1,3,2,4,5,6,7,8,9,10,11,12,13,14,15] [32916],
  .enter 32929,
  .pay ⟨43,[6,0,0,0,0,6,4,10,6,6,0,10,19,15,15,21],12,31,[]⟩,
  .image [1,0,2,3,4,5,6,7,8,9,10,11,12,13,14,15] [32929],
  .image [0,2,1,3,4,5,6,7,8,9,10,11,12,13,14,15] [32930],
  .image [0,1,3,2,4,5,6,7,8,9,10,11,12,13,14,15] [32932],
  .image [0,1,2,4,3,5,6,7,8,9,10,11,12,13,14,15] [32936],
  .enter 16705,
  .pay ⟨636,[113,0,0,0,0,47,160,125,113,117,101,226,125,164,230,265],133,503,[]⟩,
  .image [1,0,2,3,4,5,6,7,8,9,10,11,12,13,14,15] [16705],
  .image [0,2,1,3,4,5,6,7,8,9,10,11,12,13,14,15] [16706],
  .image [0,1,3,2,4,5,6,7,8,9,10,11,12,13,14,15] [16708],
  .image [0,1,2,4,3,5,6,7,8,9,10,11,12,13,14,15] [16712],
  .enter 5664,
  .pay ⟨137,[0,0,0,0,0,23,32,32,9,32,23,41,32,46,46,55],27,110,[]⟩,
  .enter 16736,
  .pay ⟨137,[0,0,0,0,0,37,37,30,37,37,10,40,30,37,40,47],23,114,[]⟩,
  .bundle [16800,20768,33184] 16800 ⟨4,[0,0,0,0,0,1,1,1,1,1,0,1,1,1,1,2],1,3,[]⟩,
  .bundle [9536,13568] 9536 ⟨144,[0,0,0,0,0,11,32,21,32,32,32,59,32,48,43,54],37,107,[]⟩,
  .pay ⟨74,[0,0,0,0,0,2,15,13,0,13,13,26,20,22,33,35],26,61,[9600,10528]⟩
]
noncomputable def out0 : List Frame := []
theorem check0 : run base page0 [initial] = some out0 := by decide +kernel

noncomputable def pages : List (List Op) := [page0]
theorem certified : Certified base pages :=
  ⟨by decide +kernel, .more check0 (.nil)⟩
end Heavy.AllLow.R_275
namespace Heavy.AllLow.R_276
set_option maxHeartbeats 6000000
set_option maxRecDepth 16384
noncomputable def base : List Nat := [6336,32944,36352,38144,59392,61440]

noncomputable def page0 : List Op := [
  .pay ⟨48,[0,0,0,0,4,4,13,17,3,3,6,16,16,13,13,23],12,36,[]⟩
]
noncomputable def out0 : List Frame := []
theorem check0 : run base page0 [initial] = some out0 := by decide +kernel

noncomputable def pages : List (List Op) := [page0]
theorem certified : Certified base pages :=
  ⟨by decide +kernel, .more check0 (.nil)⟩
end Heavy.AllLow.R_276
namespace Heavy.AllLow.R_277
set_option maxHeartbeats 6000000
set_option maxRecDepth 16384
noncomputable def base : List Nat := [6336,32944,37632,44032,52224,61440]

noncomputable def page0 : List Op := [
  .pay ⟨128,[0,0,0,0,13,13,13,26,3,3,30,43,46,30,30,76],39,89,[]⟩
]
noncomputable def out0 : List Frame := []
theorem check0 : run base page0 [initial] = some out0 := by decide +kernel

noncomputable def pages : List (List Op) := [page0]
theorem certified : Certified base pages :=
  ⟨by decide +kernel, .more check0 (.nil)⟩
end Heavy.AllLow.R_277
namespace Heavy.AllLow.R_278
set_option maxHeartbeats 6000000
set_option maxRecDepth 16384
noncomputable def base : List Nat := [6336,32944,38144,43520,52224,61440]

noncomputable def page0 : List Op := [
  .pay ⟨125,[0,0,0,0,11,11,27,38,3,24,27,51,30,27,27,65],33,92,[]⟩
]
noncomputable def out0 : List Frame := []
theorem check0 : run base page0 [initial] = some out0 := by decide +kernel

noncomputable def pages : List (List Op) := [page0]
theorem certified : Certified base pages :=
  ⟨by decide +kernel, .more check0 (.nil)⟩
end Heavy.AllLow.R_278
namespace Heavy.AllLow.R_279
set_option maxHeartbeats 6000000
set_option maxRecDepth 16384
noncomputable def base : List Nat := [6336,32992,36352,38144,59392,61440]

noncomputable def page0 : List Op := [
  .pay ⟨102,[0,0,0,0,0,0,30,30,7,7,14,37,37,30,30,44],28,74,[]⟩
]
noncomputable def out0 : List Frame := []
theorem check0 : run base page0 [initial] = some out0 := by decide +kernel

noncomputable def pages : List (List Op) := [page0]
theorem certified : Certified base pages :=
  ⟨by decide +kernel, .more check0 (.nil)⟩
end Heavy.AllLow.R_279
namespace Heavy.AllLow.R_280
set_option maxHeartbeats 6000000
set_option maxRecDepth 16384
noncomputable def base : List Nat := [6336,33120,41344,51712,52224,61440]

noncomputable def page0 : List Op := [
  .pay ⟨4,[0,0,0,0,0,1,1,1,1,0,1,1,1,1,1,2],1,3,[]⟩
]
noncomputable def out0 : List Frame := []
theorem check0 : run base page0 [initial] = some out0 := by decide +kernel

noncomputable def pages : List (List Op) := [page0]
theorem certified : Certified base pages :=
  ⟨by decide +kernel, .more check0 (.nil)⟩
end Heavy.AllLow.R_280
namespace Heavy.AllLow.R_281
set_option maxHeartbeats 6000000
set_option maxRecDepth 16384
noncomputable def base : List Nat := [6408,33072,33216,43520,52224,61440]

noncomputable def page0 : List Op := [
  .pay ⟨78,[0,0,0,16,5,5,5,5,26,16,16,32,16,16,16,42],20,58,[]⟩
]
noncomputable def out0 : List Frame := []
theorem check0 : run base page0 [initial] = some out0 := by decide +kernel

noncomputable def pages : List (List Op) := [page0]
theorem certified : Certified base pages :=
  ⟨by decide +kernel, .more check0 (.nil)⟩
end Heavy.AllLow.R_281
namespace Heavy.AllLow.R_282
set_option maxHeartbeats 6000000
set_option maxRecDepth 16384
noncomputable def base : List Nat := [6416,33120,41344,51712,52224,61440]

noncomputable def page0 : List Op := [
  .bundle [16652,16645,16646,16649,16650,16643] 16652 ⟨106,[14,14,14,14,28,17,17,19,36,14,14,33,28,28,28,36],0,92,[]⟩,
  .enter 10312,
  .pay ⟨65,[0,0,0,9,9,6,15,0,15,0,9,18,23,23,23,29],18,47,[]⟩,
  .image [0,1,2,3,4,6,5,7,8,9,10,11,12,13,14,15] [10312],
  .image [0,1,3,2,4,5,6,7,8,9,10,11,12,13,14,15] [10280,10312],
  .image [0,2,1,3,4,5,6,7,8,9,10,11,12,13,14,15] [10276,10308],
  .image [1,0,2,3,4,5,6,7,8,9,10,11,12,13,14,15] [10274,10306],
  .enter 32796,
  .pay ⟨479,[61,61,66,66,127,83,83,66,149,66,66,132,132,137,142,164],0,418,[32787]⟩,
  .image [0,2,1,3,4,5,6,7,8,9,10,11,12,13,14,15] [32796],
  .image [1,0,2,3,4,5,6,7,8,9,10,11,12,13,14,15] [32794],
  .image [0,1,3,2,4,5,6,7,8,9,10,11,12,13,14,15] [32793,32794],
  .image [0,2,1,3,4,5,6,7,8,9,10,11,12,13,14,15] [32789],
  .bundle [16560,16592] 16560 ⟨51,[0,0,0,0,8,6,6,6,14,6,6,20,9,7,19,25],18,39,[]⟩,
  .pay ⟨259,[0,0,0,0,31,27,27,27,85,27,27,85,58,54,81,135],93,193,[]⟩
]
noncomputable def out0 : List Frame := []
theorem check0 : run base page0 [initial] = some out0 := by decide +kernel

noncomputable def pages : List (List Op) := [page0]
theorem certified : Certified base pages :=
  ⟨by decide +kernel, .more check0 (.nil)⟩
end Heavy.AllLow.R_282
namespace Heavy.AllLow.R_283
set_option maxHeartbeats 6000000
set_option maxRecDepth 16384
noncomputable def base : List Nat := [6416,33184,33216,43520,52224,61440]

noncomputable def page0 : List Op := [
  .pay ⟨19,[0,0,0,0,4,1,1,2,6,4,4,8,4,4,4,10],5,14,[]⟩
]
noncomputable def out0 : List Frame := []
theorem check0 : run base page0 [initial] = some out0 := by decide +kernel

noncomputable def pages : List (List Op) := [page0]
theorem certified : Certified base pages :=
  ⟨by decide +kernel, .more check0 (.nil)⟩
end Heavy.AllLow.R_283
namespace Heavy.AllLow.R_284
set_option maxHeartbeats 6000000
set_option maxRecDepth 16384
noncomputable def base : List Nat := [6416,34176,36960,43520,52224,61440]

noncomputable def page0 : List Op := [
  .pay ⟨321,[0,0,0,0,66,29,29,7,73,66,73,132,95,66,66,168],87,234,[]⟩
]
noncomputable def out0 : List Frame := []
theorem check0 : run base page0 [initial] = some out0 := by decide +kernel

noncomputable def pages : List (List Op) := [page0]
theorem certified : Certified base pages :=
  ⟨by decide +kernel, .more check0 (.nil)⟩
end Heavy.AllLow.R_284
namespace Heavy.AllLow.R_285
set_option maxHeartbeats 6000000
set_option maxRecDepth 16384
noncomputable def base : List Nat := [6432,9536,24960,43520,52224,61440]

noncomputable def page0 : List Op := [
  .pay ⟨181,[0,0,0,0,0,23,22,12,57,45,45,68,33,67,45,78],46,135,[]⟩
]
noncomputable def out0 : List Frame := []
theorem check0 : run base page0 [initial] = some out0 := by decide +kernel

noncomputable def pages : List (List Op) := [page0]
theorem certified : Certified base pages :=
  ⟨by decide +kernel, .more check0 (.nil)⟩
end Heavy.AllLow.R_285
namespace Heavy.AllLow.R_286
set_option maxHeartbeats 6000000
set_option maxRecDepth 16384
noncomputable def base : List Nat := [6432,16832,41344,51712,52224,61440]

noncomputable def page0 : List Op := [
  .pay ⟨118,[0,0,0,0,0,10,33,33,43,6,6,22,43,33,45,45],30,88,[]⟩
]
noncomputable def out0 : List Frame := []
theorem check0 : run base page0 [initial] = some out0 := by decide +kernel

noncomputable def pages : List (List Op) := [page0]
theorem certified : Certified base pages :=
  ⟨by decide +kernel, .more check0 (.nil)⟩
end Heavy.AllLow.R_286
namespace Heavy.AllLow.R_287
set_option maxHeartbeats 6000000
set_option maxRecDepth 16384
noncomputable def base : List Nat := [6432,24960,33216,43520,52224,61440]

noncomputable def page0 : List Op := [
  .pay ⟨28,[0,0,0,0,0,3,8,8,11,3,3,6,8,8,8,11],6,22,[]⟩
]
noncomputable def out0 : List Frame := []
theorem check0 : run base page0 [initial] = some out0 := by decide +kernel

noncomputable def pages : List (List Op) := [page0]
theorem certified : Certified base pages :=
  ⟨by decide +kernel, .more check0 (.nil)⟩
end Heavy.AllLow.R_287
namespace Heavy.AllLow.R_288
set_option maxHeartbeats 6000000
set_option maxRecDepth 16384
noncomputable def base : List Nat := [6432,34560,35968,37440,59392,61440]

noncomputable def page0 : List Op := [
  .pay ⟨142,[0,0,0,0,0,27,16,16,29,18,18,43,43,43,43,77],38,104,[]⟩
]
noncomputable def out0 : List Frame := []
theorem check0 : run base page0 [initial] = some out0 := by decide +kernel

noncomputable def pages : List (List Op) := [page0]
theorem certified : Certified base pages :=
  ⟨by decide +kernel, .more check0 (.nil)⟩
end Heavy.AllLow.R_288
namespace Heavy.AllLow.R_289
set_option maxHeartbeats 6000000
set_option maxRecDepth 16384
noncomputable def base : List Nat := [6432,34560,37056,43520,52224,61440]

noncomputable def page0 : List Op := [
  .pay ⟨304,[0,0,0,0,0,70,24,24,70,69,69,70,94,69,69,162],72,232,[]⟩
]
noncomputable def out0 : List Frame := []
theorem check0 : run base page0 [initial] = some out0 := by decide +kernel

noncomputable def pages : List (List Op) := [page0]
theorem certified : Certified base pages :=
  ⟨by decide +kernel, .more check0 (.nil)⟩
end Heavy.AllLow.R_289
namespace Heavy.AllLow.R_290
set_option maxHeartbeats 6000000
set_option maxRecDepth 16384
noncomputable def base : List Nat := [6464,6528,9408,43520,52224,61440]

noncomputable def page0 : List Op := [
  .pay ⟨82,[0,0,0,0,0,0,17,17,17,14,17,31,31,31,14,28],20,62,[]⟩
]
noncomputable def out0 : List Frame := []
theorem check0 : run base page0 [initial] = some out0 := by decide +kernel

noncomputable def pages : List (List Op) := [page0]
theorem certified : Certified base pages :=
  ⟨by decide +kernel, .more check0 (.nil)⟩
end Heavy.AllLow.R_290
namespace Heavy.AllLow.R_291
set_option maxHeartbeats 6000000
set_option maxRecDepth 16384
noncomputable def base : List Nat := [6464,6528,9504,43520,52224,61440]

noncomputable def page0 : List Op := [
  .pay ⟨152,[0,0,0,0,0,20,11,11,42,35,35,57,42,55,35,70],40,112,[]⟩
]
noncomputable def out0 : List Frame := []
theorem check0 : run base page0 [initial] = some out0 := by decide +kernel

noncomputable def pages : List (List Op) := [page0]
theorem certified : Certified base pages :=
  ⟨by decide +kernel, .more check0 (.nil)⟩
end Heavy.AllLow.R_291
namespace Heavy.AllLow.R_292
set_option maxHeartbeats 6000000
set_option maxRecDepth 16384
noncomputable def base : List Nat := [6464,6528,32992,43520,52224,61440]

noncomputable def page0 : List Op := [
  .pay ⟨39,[0,0,0,0,0,8,8,8,8,7,7,15,8,7,7,22],9,30,[]⟩
]
noncomputable def out0 : List Frame := []
theorem check0 : run base page0 [initial] = some out0 := by decide +kernel

noncomputable def pages : List (List Op) := [page0]
theorem certified : Certified base pages :=
  ⟨by decide +kernel, .more check0 (.nil)⟩
end Heavy.AllLow.R_292
namespace Heavy.AllLow.R_293
set_option maxHeartbeats 6000000
set_option maxRecDepth 16384
noncomputable def base : List Nat := [6464,6528,33072,43520,52224,61440]

noncomputable def page0 : List Op := [
  .pay ⟨125,[0,0,0,0,11,11,6,21,38,27,27,54,27,27,27,65],33,92,[]⟩
]
noncomputable def out0 : List Frame := []
theorem check0 : run base page0 [initial] = some out0 := by decide +kernel

noncomputable def pages : List (List Op) := [page0]
theorem certified : Certified base pages :=
  ⟨by decide +kernel, .more check0 (.nil)⟩
end Heavy.AllLow.R_293
namespace Heavy.AllLow.R_294
set_option maxHeartbeats 6000000
set_option maxRecDepth 16384
noncomputable def base : List Nat := [6464,9312,24960,43520,52224,61440]

noncomputable def page0 : List Op := [
  .pay ⟨389,[0,0,0,0,0,66,95,51,80,111,66,140,74,162,96,156],87,302,[]⟩
]
noncomputable def out0 : List Frame := []
theorem check0 : run base page0 [initial] = some out0 := by decide +kernel

noncomputable def pages : List (List Op) := [page0]
theorem certified : Certified base pages :=
  ⟨by decide +kernel, .more check0 (.nil)⟩
end Heavy.AllLow.R_294
namespace Heavy.AllLow.R_295
set_option maxHeartbeats 6000000
set_option maxRecDepth 16384
noncomputable def base : List Nat := [6464,9408,37248,43520,52224,61440]

noncomputable def page0 : List Op := [
  .pay ⟨27,[0,0,0,0,0,0,7,4,4,4,8,8,8,8,8,13],7,20,[]⟩
]
noncomputable def out0 : List Frame := []
theorem check0 : run base page0 [initial] = some out0 := by decide +kernel

noncomputable def pages : List (List Op) := [page0]
theorem certified : Certified base pages :=
  ⟨by decide +kernel, .more check0 (.nil)⟩
end Heavy.AllLow.R_295
namespace Heavy.AllLow.R_296
set_option maxHeartbeats 6000000
set_option maxRecDepth 16384
noncomputable def base : List Nat := [6464,9504,37248,43520,52224,61440]

noncomputable def page0 : List Op := [
  .pay ⟨226,[0,0,0,0,0,40,27,27,67,66,40,66,66,79,39,105],54,172,[]⟩
]
noncomputable def out0 : List Frame := []
theorem check0 : run base page0 [initial] = some out0 := by decide +kernel

noncomputable def pages : List (List Op) := [page0]
theorem certified : Certified base pages :=
  ⟨by decide +kernel, .more check0 (.nil)⟩
end Heavy.AllLow.R_296
namespace Heavy.AllLow.R_297
set_option maxHeartbeats 6000000
set_option maxRecDepth 16384
noncomputable def base : List Nat := [6464,9504,43520,49536,52224,61440]

noncomputable def page0 : List Op := [
  .pay ⟨163,[0,0,0,0,0,27,31,45,58,12,39,43,31,39,57,69],36,127,[]⟩
]
noncomputable def out0 : List Frame := []
theorem check0 : run base page0 [initial] = some out0 := by decide +kernel

noncomputable def pages : List (List Op) := [page0]
theorem certified : Certified base pages :=
  ⟨by decide +kernel, .more check0 (.nil)⟩
end Heavy.AllLow.R_297
namespace Heavy.AllLow.R_298
set_option maxHeartbeats 6000000
set_option maxRecDepth 16384
noncomputable def base : List Nat := [6464,9792,41344,51712,52224,61440]

noncomputable def page0 : List Op := [
  .pay ⟨81,[0,0,0,0,0,0,30,7,14,23,23,30,7,30,23,30],21,60,[]⟩
]
noncomputable def out0 : List Frame := []
theorem check0 : run base page0 [initial] = some out0 := by decide +kernel

noncomputable def pages : List (List Op) := [page0]
theorem certified : Certified base pages :=
  ⟨by decide +kernel, .more check0 (.nil)⟩
end Heavy.AllLow.R_298
namespace Heavy.AllLow.R_299
set_option maxHeartbeats 6000000
set_option maxRecDepth 16384
noncomputable def base : List Nat := [6464,9984,41344,51712,52224,61440]

noncomputable def page0 : List Op := [
  .pay ⟨86,[0,0,0,0,0,0,8,0,35,27,27,35,8,27,27,27],24,62,[]⟩
]
noncomputable def out0 : List Frame := []
theorem check0 : run base page0 [initial] = some out0 := by decide +kernel

noncomputable def pages : List (List Op) := [page0]
theorem certified : Certified base pages :=
  ⟨by decide +kernel, .more check0 (.nil)⟩
end Heavy.AllLow.R_299
