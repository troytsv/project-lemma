module

public import Lemma040.Route

@[expose] public section

namespace Heavy.AllLow.R_561
set_option maxHeartbeats 6000000
set_option maxRecDepth 16384
noncomputable def base : List Nat := [8864,21536,33984,34560,59392,61440]

noncomputable def page0 : List Op := [
  .enter 9240,
  .pay ⟨44,[0,0,0,6,6,6,3,9,3,9,12,0,14,20,14,20],12,32,[]⟩,
  .image [0,1,3,2,4,5,6,7,8,9,10,11,12,13,14,15] [9240],
  .image [0,2,1,3,4,5,6,7,8,9,10,11,12,13,14,15] [9236],
  .image [0,1,2,4,3,5,6,7,8,9,10,11,12,13,14,15] [9234,9236],
  .image [1,0,2,3,4,5,6,7,8,9,10,11,12,13,14,15] [9226,9234],
  .image [0,1,3,2,4,5,6,7,8,9,10,11,12,13,14,15] [9225,9226],
  .image [0,2,1,3,4,5,6,7,8,9,10,11,12,13,14,15] [9221],
  .enter 32820,
  .enter 16784,
  .pay ⟨97,[0,0,15,0,22,23,13,21,21,22,27,0,23,31,30,36],17,80,[]⟩,
  .image [0,1,4,3,2,5,6,7,8,9,10,11,12,13,14,15] [16784],
  .image [0,1,2,3,4,5,8,9,6,7,10,11,12,13,14,15] [16772,16784],
  .enter 32803,
  .pay ⟨119,[16,16,16,14,16,32,23,23,23,23,32,16,25,41,41,41],0,103,[]⟩,
  .image [0,3,2,1,4,5,6,7,8,9,10,11,12,13,14,15] [32803],
  .image [1,0,2,3,4,5,6,7,8,9,10,11,12,13,14,15] [32809],
  .enter 16736,
  .pay ⟨75,[0,0,8,0,8,24,16,16,16,16,16,2,17,19,19,35],16,59,[]⟩,
  .pay ⟨331,[0,0,45,0,45,84,27,66,27,66,81,27,76,115,103,157],90,268,[8544]⟩,
  .image [0,2,1,3,4,5,6,7,8,9,10,11,12,13,14,15] [32820],
  .image [0,1,2,4,3,5,6,7,8,9,10,11,12,13,14,15] [32818,32820],
  .image [1,0,2,3,4,5,6,7,8,9,10,11,12,13,14,15] [32810,32818],
  .image [0,1,3,2,4,5,6,7,8,9,10,11,12,13,14,15] [32809,32810,32820],
  .image [0,2,1,3,4,5,6,7,8,9,10,11,12,13,14,15] [32805],
  .enter 16961,
  .pay ⟨48,[9,0,0,0,0,7,9,10,6,13,9,0,14,18,20,20],12,36,[]⟩,
  .image [1,0,2,3,4,5,6,7,8,9,10,11,12,13,14,15] [16961],
  .image [0,1,2,3,4,5,8,9,6,7,10,11,12,13,14,15] [16961,16962],
  .image [0,2,1,3,4,5,6,7,8,9,10,11,12,13,14,15] [16770,16962],
  .image [0,1,3,2,4,5,6,7,8,9,10,11,12,13,14,15] [16772,16964],
  .image [0,1,2,4,3,5,6,7,8,9,10,11,12,13,14,15] [16776,16968],
  .enter 9488,
  .pay ⟨199,[0,0,0,0,66,34,12,46,66,34,78,0,51,85,51,63],36,163,[]⟩,
  .image [0,1,2,4,3,5,6,7,8,9,10,11,12,13,14,15] [9488],
  .image [0,1,2,3,4,5,8,9,6,7,10,11,12,13,14,15] [9480,9488],
  .image [0,1,3,2,4,5,6,7,8,9,10,11,12,13,14,15] [9288,9480],
  .image [0,2,1,3,4,5,6,7,8,9,10,11,12,13,14,15] [9284,9476],
  .image [1,0,2,3,4,5,6,7,8,9,10,11,12,13,14,15] [9282,9474],
  .bundle [17216,16832] 17216 ⟨23,[0,0,0,0,0,5,6,6,6,6,7,2,5,6,7,8],4,19,[]⟩,
  .enter 6720,
  .pay ⟨37,[0,0,0,0,0,7,9,9,3,10,10,9,9,11,11,14],7,30,[]⟩,
  .image [0,1,2,3,4,5,8,9,6,7,10,11,12,13,14,15] [6720],
  .bundle [16736,33120] 16736 ⟨4,[0,0,0,0,0,1,1,1,1,1,1,0,1,1,1,2],1,3,[]⟩,
  .enter 33072,
  .pay ⟨25,[0,0,0,0,6,6,0,6,6,6,6,0,7,7,7,13],6,19,[]⟩,
  .image [0,1,2,4,3,5,6,7,8,9,10,11,12,13,14,15] [33072],
  .image [0,1,2,3,4,5,8,9,6,7,10,11,12,13,14,15] [33064,33072],
  .image [0,1,3,2,4,5,6,7,8,9,10,11,12,13,14,15] [32872,33064],
  .image [0,2,1,3,4,5,6,7,8,9,10,11,12,13,14,15] [32868,33060],
  .image [1,0,2,3,4,5,6,7,8,9,10,11,12,13,14,15] [32866,33058],
  .bundle [12608,9536] 12608 ⟨8,[0,0,0,0,0,1,2,2,2,2,3,0,2,3,2,3],2,6,[]⟩,
  .pay ⟨68,[0,0,0,0,0,12,3,15,3,15,18,12,14,26,26,32],24,56,[8544]⟩
]
noncomputable def out0 : List Frame := []
theorem check0 : run base page0 [initial] = some out0 := by decide +kernel

noncomputable def pages : List (List Op) := [page0]
theorem certified : Certified base pages :=
  ⟨by decide +kernel, .more check0 (.nil)⟩
end Heavy.AllLow.R_561
namespace Heavy.AllLow.R_562
set_option maxHeartbeats 6000000
set_option maxRecDepth 16384
noncomputable def base : List Nat := [8896,13568,19968,34560,59392,61440]

noncomputable def page0 : List Op := [
  .pay ⟨62,[0,0,0,0,0,0,8,8,15,23,23,8,15,23,23,15],16,46,[]⟩
]
noncomputable def out0 : List Frame := []
theorem check0 : run base page0 [initial] = some out0 := by decide +kernel

noncomputable def pages : List (List Op) := [page0]
theorem certified : Certified base pages :=
  ⟨by decide +kernel, .more check0 (.nil)⟩
end Heavy.AllLow.R_562
namespace Heavy.AllLow.R_563
set_option maxHeartbeats 6000000
set_option maxRecDepth 16384
noncomputable def base : List Nat := [8896,17728,36352,37248,59392,61440]

noncomputable def page0 : List Op := [
  .pay ⟨30,[0,0,0,0,0,0,11,6,6,6,6,6,6,11,11,12],7,23,[]⟩
]
noncomputable def out0 : List Frame := []
theorem check0 : run base page0 [initial] = some out0 := by decide +kernel

noncomputable def pages : List (List Op) := [page0]
theorem certified : Certified base pages :=
  ⟨by decide +kernel, .more check0 (.nil)⟩
end Heavy.AllLow.R_563
namespace Heavy.AllLow.R_564
set_option maxHeartbeats 6000000
set_option maxRecDepth 16384
noncomputable def base : List Nat := [8896,19968,34560,38016,59392,61440]

noncomputable def page0 : List Op := [
  .pay ⟨79,[0,0,0,0,0,0,7,14,22,29,29,22,7,29,22,29],21,58,[]⟩
]
noncomputable def out0 : List Frame := []
theorem check0 : run base page0 [initial] = some out0 := by decide +kernel

noncomputable def pages : List (List Op) := [page0]
theorem certified : Certified base pages :=
  ⟨by decide +kernel, .more check0 (.nil)⟩
end Heavy.AllLow.R_564
namespace Heavy.AllLow.R_565
set_option maxHeartbeats 6000000
set_option maxRecDepth 16384
noncomputable def base : List Nat := [8896,22592,25856,35200,36352,61440]

noncomputable def page0 : List Op := [
  .pay ⟨83,[0,0,0,0,0,0,10,21,21,21,21,32,21,31,21,32],20,63,[]⟩
]
noncomputable def out0 : List Frame := []
theorem check0 : run base page0 [initial] = some out0 := by decide +kernel

noncomputable def pages : List (List Op) := [page0]
theorem certified : Certified base pages :=
  ⟨by decide +kernel, .more check0 (.nil)⟩
end Heavy.AllLow.R_565
namespace Heavy.AllLow.R_566
set_option maxHeartbeats 6000000
set_option maxRecDepth 16384
noncomputable def base : List Nat := [8896,25856,35200,36352,49248,61440]

noncomputable def page0 : List Op := [
  .pay ⟨5,[0,0,0,0,0,1,1,1,1,1,1,1,1,2,2,2],1,4,[]⟩
]
noncomputable def out0 : List Frame := []
theorem check0 : run base page0 [initial] = some out0 := by decide +kernel

noncomputable def pages : List (List Op) := [page0]
theorem certified : Certified base pages :=
  ⟨by decide +kernel, .more check0 (.nil)⟩
end Heavy.AllLow.R_566
namespace Heavy.AllLow.R_567
set_option maxHeartbeats 6000000
set_option maxRecDepth 16384
noncomputable def base : List Nat := [8976,11392,36352,41056,51456,61440]

noncomputable def page0 : List Op := [
  .pay ⟨181,[0,0,0,0,31,18,18,57,31,31,57,57,39,88,39,57],36,145,[]⟩
]
noncomputable def out0 : List Frame := []
theorem check0 : run base page0 [initial] = some out0 := by decide +kernel

noncomputable def pages : List (List Op) := [page0]
theorem certified : Certified base pages :=
  ⟨by decide +kernel, .more check0 (.nil)⟩
end Heavy.AllLow.R_567
namespace Heavy.AllLow.R_568
set_option maxHeartbeats 6000000
set_option maxRecDepth 16384
noncomputable def base : List Nat := [8992,11328,36352,45184,51456,61440]

noncomputable def page0 : List Op := [
  .pay ⟨91,[0,0,0,0,0,16,27,0,16,16,27,27,27,43,27,27],21,70,[]⟩
]
noncomputable def out0 : List Frame := []
theorem check0 : run base page0 [initial] = some out0 := by decide +kernel

noncomputable def pages : List (List Op) := [page0]
theorem certified : Certified base pages :=
  ⟨by decide +kernel, .more check0 (.nil)⟩
end Heavy.AllLow.R_568
namespace Heavy.AllLow.R_569
set_option maxHeartbeats 6000000
set_option maxRecDepth 16384
noncomputable def base : List Nat := [8992,14400,36352,42112,51456,61440]

noncomputable def page0 : List Op := [
  .pay ⟨65,[0,0,0,0,0,7,20,6,21,10,9,23,20,27,14,23],15,50,[]⟩
]
noncomputable def out0 : List Frame := []
theorem check0 : run base page0 [initial] = some out0 := by decide +kernel

noncomputable def pages : List (List Op) := [page0]
theorem certified : Certified base pages :=
  ⟨by decide +kernel, .more check0 (.nil)⟩
end Heavy.AllLow.R_569
namespace Heavy.AllLow.R_570
set_option maxHeartbeats 6000000
set_option maxRecDepth 16384
noncomputable def base : List Nat := [8992,17728,36352,37248,59392,61440]

noncomputable def page0 : List Op := [
  .pay ⟨254,[0,0,0,0,0,43,43,74,86,51,51,39,74,74,74,113],55,199,[]⟩
]
noncomputable def out0 : List Frame := []
theorem check0 : run base page0 [initial] = some out0 := by decide +kernel

noncomputable def pages : List (List Op) := [page0]
theorem certified : Certified base pages :=
  ⟨by decide +kernel, .more check0 (.nil)⟩
end Heavy.AllLow.R_570
namespace Heavy.AllLow.R_571
set_option maxHeartbeats 6000000
set_option maxRecDepth 16384
noncomputable def base : List Nat := [9024,9264,17792,38400,59392,61440]

noncomputable def page0 : List Op := [
  .pay ⟨53,[0,0,0,0,12,12,6,6,12,12,18,0,17,23,17,17],12,41,[]⟩
]
noncomputable def out0 : List Frame := []
theorem check0 : run base page0 [initial] = some out0 := by decide +kernel

noncomputable def pages : List (List Op) := [page0]
theorem certified : Certified base pages :=
  ⟨by decide +kernel, .more check0 (.nil)⟩
end Heavy.AllLow.R_571
namespace Heavy.AllLow.R_572
set_option maxHeartbeats 6000000
set_option maxRecDepth 16384
noncomputable def base : List Nat := [9024,9600,22016,36352,59392,61440]

noncomputable def page0 : List Op := [
  .pay ⟨46,[0,0,0,0,0,0,4,4,8,17,17,13,13,17,13,13],12,34,[]⟩
]
noncomputable def out0 : List Frame := []
theorem check0 : run base page0 [initial] = some out0 := by decide +kernel

noncomputable def pages : List (List Op) := [page0]
theorem certified : Certified base pages :=
  ⟨by decide +kernel, .more check0 (.nil)⟩
end Heavy.AllLow.R_572
namespace Heavy.AllLow.R_573
set_option maxHeartbeats 6000000
set_option maxRecDepth 16384
noncomputable def base : List Nat := [9024,9600,32992,50688,59392,61440]

noncomputable def page0 : List Op := [
  .pay ⟨83,[0,0,0,0,0,10,21,21,32,21,21,0,21,32,21,31],20,63,[]⟩
]
noncomputable def out0 : List Frame := []
theorem check0 : run base page0 [initial] = some out0 := by decide +kernel

noncomputable def pages : List (List Op) := [page0]
theorem certified : Certified base pages :=
  ⟨by decide +kernel, .more check0 (.nil)⟩
end Heavy.AllLow.R_573
namespace Heavy.AllLow.R_574
set_option maxHeartbeats 6000000
set_option maxRecDepth 16384
noncomputable def base : List Nat := [9024,9600,33072,50688,59392,61440]

noncomputable def page0 : List Op := [
  .pay ⟨301,[0,0,0,0,25,25,66,66,157,69,69,6,60,132,69,94],75,226,[]⟩
]
noncomputable def out0 : List Frame := []
theorem check0 : run base page0 [initial] = some out0 := by decide +kernel

noncomputable def pages : List (List Op) := [page0]
theorem certified : Certified base pages :=
  ⟨by decide +kernel, .more check0 (.nil)⟩
end Heavy.AllLow.R_574
namespace Heavy.AllLow.R_575
set_option maxHeartbeats 6000000
set_option maxRecDepth 16384
noncomputable def base : List Nat := [9024,11392,21120,36352,51456,61440]

noncomputable def page0 : List Op := [
  .pay ⟨18,[0,0,0,0,0,0,5,5,5,5,5,5,5,5,5,5],3,15,[]⟩
]
noncomputable def out0 : List Frame := []
theorem check0 : run base page0 [initial] = some out0 := by decide +kernel

noncomputable def pages : List (List Op) := [page0]
theorem certified : Certified base pages :=
  ⟨by decide +kernel, .more check0 (.nil)⟩
end Heavy.AllLow.R_575
namespace Heavy.AllLow.R_576
set_option maxHeartbeats 6000000
set_option maxRecDepth 16384
noncomputable def base : List Nat := [9024,11392,36352,37056,51456,61440]

noncomputable def page0 : List Op := [
  .pay ⟨427,[0,0,0,0,0,0,85,84,85,88,87,87,162,169,162,165],93,334,[]⟩
]
noncomputable def out0 : List Frame := []
theorem check0 : run base page0 [initial] = some out0 := by decide +kernel

noncomputable def pages : List (List Op) := [page0]
theorem certified : Certified base pages :=
  ⟨by decide +kernel, .more check0 (.nil)⟩
end Heavy.AllLow.R_576
namespace Heavy.AllLow.R_577
set_option maxHeartbeats 6000000
set_option maxRecDepth 16384
noncomputable def base : List Nat := [9024,14464,19712,36352,49344,61440]

noncomputable def page0 : List Op := [
  .pay ⟨40,[0,0,0,0,0,0,11,11,9,9,11,11,11,11,13,13],7,33,[]⟩
]
noncomputable def out0 : List Frame := []
theorem check0 : run base page0 [initial] = some out0 := by decide +kernel

noncomputable def pages : List (List Op) := [page0]
theorem certified : Certified base pages :=
  ⟨by decide +kernel, .more check0 (.nil)⟩
end Heavy.AllLow.R_577
namespace Heavy.AllLow.R_578
set_option maxHeartbeats 6000000
set_option maxRecDepth 16384
noncomputable def base : List Nat := [9024,17280,36352,38144,59392,61440]

noncomputable def page0 : List Op := [
  .pay ⟨58,[0,0,0,0,0,0,9,9,18,18,22,13,13,13,13,26],14,44,[]⟩
]
noncomputable def out0 : List Frame := []
theorem check0 : run base page0 [initial] = some out0 := by decide +kernel

noncomputable def pages : List (List Op) := [page0]
theorem certified : Certified base pages :=
  ⟨by decide +kernel, .more check0 (.nil)⟩
end Heavy.AllLow.R_578
namespace Heavy.AllLow.R_579
set_option maxHeartbeats 6000000
set_option maxRecDepth 16384
noncomputable def base : List Nat := [9024,17792,32992,38400,59392,61440]

noncomputable def page0 : List Op := [
  .pay ⟨39,[0,0,0,0,0,10,10,10,10,10,10,0,10,10,10,20],9,30,[]⟩
]
noncomputable def out0 : List Frame := []
theorem check0 : run base page0 [initial] = some out0 := by decide +kernel

noncomputable def pages : List (List Op) := [page0]
theorem certified : Certified base pages :=
  ⟨by decide +kernel, .more check0 (.nil)⟩
end Heavy.AllLow.R_579
namespace Heavy.AllLow.R_580
set_option maxHeartbeats 6000000
set_option maxRecDepth 16384
noncomputable def base : List Nat := [9024,17792,33072,38400,59392,61440]

noncomputable def page0 : List Op := [
  .enter 9240,
  .enter 6408,
  .pay ⟨124,[0,0,0,23,18,18,18,18,41,24,24,23,29,41,41,47],18,106,[]⟩,
  .enter 9252,
  .pay ⟨471,[39,39,78,78,85,85,69,62,138,117,140,39,117,147,131,163],21,411,[]⟩,
  .image [0,2,1,3,4,5,6,7,8,9,10,11,12,13,14,15] [9252],
  .image [1,0,2,3,4,5,6,7,8,9,10,11,12,13,14,15] [9250],
  .enter 16913,
  .pay ⟨29,[4,0,0,4,8,4,4,4,8,8,8,2,7,9,9,9],4,25,[]⟩,
  .image [1,0,2,3,4,5,6,7,8,9,10,11,12,13,14,15] [16913],
  .image [0,2,1,3,4,5,6,7,8,9,10,11,12,13,14,15] [16914],
  .enter 8864,
  .pay ⟨59,[0,0,0,9,14,13,8,13,13,16,14,0,14,22,19,19],10,49,[]⟩,
  .enter 32968,
  .pay ⟨135,[0,0,0,27,18,18,27,27,45,34,34,9,34,36,36,54],20,115,[]⟩,
  .enter 18960,
  .pay ⟨160,[0,0,0,22,45,23,21,23,65,44,45,23,25,45,46,46],25,135,[]⟩,
  .enter 33036,
  .pay ⟨244,[27,27,48,48,48,48,39,31,91,48,52,27,48,66,70,96],3,214,[]⟩,
  .image [0,2,1,3,4,5,6,7,8,9,10,11,12,13,14,15] [33036],
  .image [1,0,2,3,4,5,6,7,8,9,10,11,12,13,14,15] [33034],
  .bundle [8964,8961,8962] 8964 ⟨2993,[286,286,286,574,632,402,411,431,900,697,802,286,715,985,860,1059],232,2533,[11296]⟩,
  .enter 33860,
  .pay ⟨75,[0,0,6,18,24,6,12,8,20,12,26,0,19,31,21,25],12,63,[]⟩,
  .image [0,2,1,3,4,5,6,7,8,9,10,11,12,13,14,15] [33860],
  .image [1,0,2,3,4,5,6,7,8,9,10,11,12,13,14,15] [33858],
  .bundle [34308,34305,34306] 34308 ⟨497,[42,42,42,93,105,66,71,66,149,125,147,42,123,152,135,177],48,419,[11296]⟩,
  .enter 33416,
  .pay ⟨444,[0,0,0,63,95,32,43,63,138,136,126,21,126,127,117,179],96,348,[]⟩,
  .enter 6416,
  .pay ⟨338,[0,0,0,33,84,33,33,35,119,69,68,51,84,117,116,117],69,269,[]⟩,
  .bundle [11296,9312,33888,35904,35080] 11296 ⟨17,[0,0,0,3,3,3,3,2,5,3,5,3,3,6,5,6],3,14,[]⟩,
  .enter 17504,
  .pay ⟨163,[0,0,0,21,40,26,34,16,43,31,47,0,38,55,57,57],35,135,[7424]⟩,
  .enter 16976,
  .pay ⟨325,[0,0,0,39,105,66,66,43,109,78,82,21,39,87,91,126],51,274,[]⟩,
  .enter 41092,
  .pay ⟨1033,[0,0,99,120,233,113,128,171,313,203,291,12,249,389,258,374],240,880,[17040]⟩,
  .image [0,2,1,3,4,5,6,7,8,9,10,11,12,13,14,15] [41092],
  .image [1,0,2,3,4,5,6,7,8,9,10,11,12,13,14,15] [41090],
  .enter 16944,
  .pay ⟨544,[0,0,0,51,141,90,55,90,145,133,141,0,156,211,168,168],102,442,[]⟩,
  .enter 32976,
  .pay ⟨292,[0,0,0,28,83,43,49,43,92,68,71,6,68,83,86,117],55,237,[]⟩,
  .enter 12448,
  .pay ⟨308,[0,0,0,60,60,60,38,60,98,47,69,0,96,125,87,96],54,254,[]⟩,
  .enter 7424,
  .pay ⟨45,[0,0,0,0,5,5,5,1,18,5,13,12,12,17,13,17],10,35,[]⟩,
  .enter 17040,
  .pay ⟨327,[0,0,0,50,94,44,50,50,100,75,75,2,75,102,102,121],56,271,[]⟩,
  .enter 17952,
  .pay ⟨799,[0,0,0,78,141,219,115,63,178,271,297,42,156,235,261,261],126,673,[]⟩
]
noncomputable def out0 : List Frame := [⟨[9240],[],[17040,7424,12448,32976,16944,41089,41090,41092,16976,17504,11296,9312,33888,35904,35080,6416,33416,34308,34305,34306,33857,33858,33860,8964,8961,8962,33033,33034,33036,18960,32968,8864,16916,16914,16913,9249,9250,9252,6408],[17952]⟩,⟨[],[],[],[9240]⟩]
theorem check0 : run base page0 [initial] = some out0 := by decide +kernel

noncomputable def page1 : List Op := [
  .enter 33984,
  .pay ⟨31,[0,0,0,3,8,5,5,5,10,5,9,1,6,11,7,12],6,26,[]⟩,
  .enter 16936,
  .pay ⟨570,[0,0,0,132,99,99,55,55,176,154,154,4,126,185,185,196],132,493,[20560]⟩,
  .pay ⟨49,[0,0,0,9,13,4,6,5,15,9,14,3,10,19,15,17],12,44,[9376,36352]⟩,
  .image [0,1,2,3,5,4,6,7,8,9,10,11,12,13,14,15] [9240],
  .image [0,1,3,2,4,5,6,7,8,9,10,11,12,13,14,15] [9240,9256],
  .image [0,1,2,3,4,5,7,6,8,10,9,11,12,14,13,15] [9236,9240,9252,9256],
  .image [0,2,1,3,4,5,6,7,8,9,10,11,12,13,14,15] [9236,9252,16916,16932],
  .image [1,0,2,3,4,5,6,7,8,9,10,11,12,13,14,15] [9234,9250,16914,16930],
  .enter 32961,
  .pay ⟨11,[2,0,0,0,2,2,2,2,4,2,2,0,3,3,3,5],2,9,[]⟩,
  .image [1,0,2,3,4,5,6,7,8,9,10,11,12,13,14,15] [32961],
  .image [0,2,1,3,4,5,6,7,8,9,10,11,12,13,14,15] [32962],
  .image [0,1,3,2,4,5,6,7,8,9,10,11,12,13,14,15] [32964],
  .enter 6464,
  .pay ⟨977,[0,0,0,0,102,102,201,137,338,138,170,201,234,300,332,435],204,773,[]⟩,
  .image [0,1,2,3,4,5,7,6,8,10,9,11,12,14,13,15] [6464],
  .enter 33472,
  .pay ⟨5,[0,0,0,0,1,1,1,1,2,1,1,0,1,1,2,2],1,4,[]⟩,
  .image [0,1,2,3,4,5,7,6,8,10,9,11,12,14,13,15] [33472],
  .enter 6408,
  .pay ⟨392,[0,0,0,69,66,66,46,46,161,70,70,69,93,115,115,159],72,320,[]⟩,
  .image [0,1,3,2,4,5,6,7,8,9,10,11,12,13,14,15] [6408],
  .image [0,2,1,3,4,5,6,7,8,9,10,11,12,13,14,15] [6404],
  .image [1,0,2,3,4,5,6,7,8,9,10,11,12,13,14,15] [6402],
  .bundle [34305,34306,34308,34312] 34305 ⟨42,[5,5,5,5,6,6,6,6,13,11,11,6,10,12,12,17],3,35,[]⟩,
  .enter 35008,
  .pay ⟨10,[0,0,0,0,1,1,2,2,4,2,2,2,2,3,3,4],2,8,[]⟩,
  .enter 11296,
  .pay ⟨16,[0,0,0,0,2,3,2,1,5,3,4,3,4,6,6,6],4,12,[]⟩,
  .image [0,1,2,3,5,4,6,7,8,9,10,11,12,13,14,15] [11296],
  .image [0,1,2,3,4,5,7,6,8,10,9,11,12,14,13,15] [11280,11296],
  .enter 33860,
  .enter 33410,
  .bundle [33033,33029,33036,33027,33034] 33033 ⟨355,[45,66,69,45,60,60,69,66,105,84,87,45,70,97,97,130],0,325,[]⟩,
  .bundle [35080,37128] 35080 ⟨12,[0,2,2,2,2,2,3,3,4,3,3,2,2,3,3,4],0,10,[]⟩,
  .image [3,1,2,0,4,5,6,7,8,9,10,11,12,13,14,15] [35080,37128],
  .enter 33041,
  .pay ⟨110,[13,18,21,0,26,13,21,24,32,25,25,13,17,32,29,43],9,88,[]⟩,
  .image [0,1,2,3,5,4,6,7,8,9,10,11,12,13,14,15] [33041],
  .image [3,1,2,0,4,5,6,7,8,9,10,11,12,13,14,15] [33041,33057],
  .bundle [33416,49672] 33416 ⟨167,[6,18,18,18,30,30,32,36,44,50,42,18,33,41,45,63],18,143,[]⟩,
  .image [3,1,2,0,4,5,6,7,8,9,10,11,12,13,14,15] [33416],
  .enter 33857,
  .pay ⟨246,[27,27,27,0,52,52,54,45,70,52,70,27,41,70,61,95],27,210,[]⟩,
  .image [3,1,2,0,4,5,6,7,8,9,10,11,12,13,14,15] [33857],
  .pay ⟨948,[0,131,139,0,147,147,196,188,261,212,220,123,123,279,279,393],171,834,[]⟩,
  .image [1,0,2,3,4,5,6,7,8,9,10,11,12,13,14,15] [33410],
  .image [0,3,2,1,4,5,6,7,8,9,10,11,12,13,14,15] [33410],
  .bundle [33027,33033,33034] 33027 ⟨185,[27,27,36,27,30,30,36,27,57,36,45,27,38,56,56,68],0,161,[35456]⟩,
  .enter 16992,
  .pay ⟨133,[0,0,6,0,18,30,36,16,34,36,40,6,27,33,43,51],30,109,[]⟩,
  .image [0,1,2,3,5,4,6,7,8,9,10,11,12,13,14,15] [16992],
  .enter 35074,
  .pay ⟨362,[0,63,33,0,36,36,71,54,128,71,96,63,63,92,84,162],75,308,[]⟩,
  .image [1,0,2,3,4,5,6,7,8,9,10,11,12,13,14,15] [35074],
  .image [0,3,2,1,4,5,6,7,8,9,10,11,12,13,14,15] [35074],
  .enter 35456,
  .pay ⟨67,[0,0,10,0,10,10,10,15,25,17,15,15,5,15,18,30],12,55,[]⟩,
  .pay ⟨22,[0,0,3,0,3,3,4,3,7,4,6,0,6,7,6,9],6,19,[]⟩,
  .image [0,2,1,3,4,5,6,7,8,9,10,11,12,13,14,15] [33860],
  .image [0,1,2,3,4,5,7,6,8,10,9,11,12,14,13,15] [33858,33860],
  .image [1,0,2,3,4,5,6,7,8,9,10,11,12,13,14,15] [33410,33858],
  .image [0,1,3,2,4,5,6,7,8,9,10,11,12,13,14,15] [33412,33860]
]
noncomputable def out1 : List Frame := [⟨[],[],[18960,18976,11280,11296,35008,34305,34306,34308,34312,6401,6402,6404,6408,33984,33472,6528,6464,32968,32964,32962,32961,9233,9249,16913,16929,9234,9250,16914,16930,16916,16920,16932,16936,9236,9252,9256,9240],[33416,33864,33409,33857,33410,33412,33858,33860]⟩]
theorem check1 : run base page1 out0 = some out1 := by decide +kernel

noncomputable def page2 : List Op := [
  .bundle [33033,33027,33029,33034,33036,33030] 33033 ⟨45,[7,7,7,7,7,7,7,7,14,9,9,7,10,15,15,17],0,38,[]⟩,
  .enter 16992,
  .pay ⟨46,[0,0,0,0,4,16,16,7,11,16,10,1,10,12,18,15],8,39,[6432,6912]⟩,
  .image [0,1,2,3,5,4,6,7,8,9,10,11,12,13,14,15] [16992],
  .image [0,1,2,3,4,5,7,6,8,10,9,11,12,14,13,15] [16976,16992],
  .enter 6432,
  .pay ⟨302,[0,0,0,0,48,96,37,37,122,58,58,48,69,85,85,117],63,260,[12432,20560]⟩,
  .image [0,1,2,3,5,4,6,7,8,9,10,11,12,13,14,15] [6432],
  .enter 17056,
  .pay ⟨59,[0,0,0,0,6,18,9,18,15,18,12,0,14,17,23,20],12,50,[6912]⟩,
  .image [0,1,2,3,5,4,6,7,8,9,10,11,12,13,14,15] [17056],
  .image [0,1,2,3,4,5,7,6,8,10,9,11,12,14,13,15] [17040,17056],
  .enter 32992,
  .pay ⟨76,[0,0,0,0,14,27,14,14,28,14,14,3,16,20,20,33],15,64,[8848,17488]⟩,
  .image [0,1,2,3,5,4,6,7,8,9,10,11,12,13,14,15] [32992],
  .enter 16944,
  .pay ⟨238,[0,0,0,0,45,45,19,45,64,58,45,0,78,97,84,84],51,187,[]⟩,
  .image [0,1,2,3,4,5,7,6,8,10,9,11,12,14,13,15] [16944],
  .bundle [33888,33872] 33888 ⟨220,[0,0,0,0,40,40,40,26,66,40,47,17,38,74,81,95],59,178,[7424]⟩,
  .image [0,1,2,3,4,5,7,6,8,10,9,11,12,14,13,15] [33872,33888],
  .enter 6912,
  .pay ⟨45,[0,0,0,0,5,5,1,5,18,13,5,12,12,13,17,17],10,35,[]⟩,
  .image [0,1,2,3,4,5,7,6,8,10,9,11,12,14,13,15] [6912],
  .enter 35456,
  .pay ⟨138,[0,0,0,0,13,13,10,24,47,43,24,24,28,38,43,65],39,118,[12432,12448]⟩,
  .image [0,1,2,3,4,5,7,6,8,10,9,11,12,14,13,15] [35456],
  .enter 35074,
  .pay ⟨206,[0,21,0,0,21,21,28,28,77,37,37,21,45,64,64,87],63,178,[]⟩,
  .image [1,0,2,3,4,5,6,7,8,9,10,11,12,13,14,15] [35074],
  .image [0,2,1,3,4,5,6,7,8,9,10,11,12,13,14,15] [35074],
  .image [0,1,3,2,4,5,6,7,8,9,10,11,12,13,14,15] [35076],
  .enter 17488,
  .pay ⟨136,[0,0,0,0,26,26,26,16,42,26,31,0,31,42,47,57],37,115,[8848,36352]⟩,
  .image [0,1,2,3,5,4,6,7,8,9,10,11,12,13,14,15] [17488],
  .image [0,1,2,3,4,5,7,6,8,10,9,11,12,14,13,15] [17488,17504],
  .bundle [9744,9760,17936,17952] 9744 ⟨239,[0,0,0,0,45,45,31,31,62,73,73,6,78,73,73,87],48,191,[]⟩,
  .pay ⟨17,[0,0,0,0,2,2,2,2,6,3,3,0,5,6,6,7],6,15,[36352]⟩
]
noncomputable def out2 : List Frame := []
theorem check2 : run base page2 out1 = some out2 := by decide +kernel

noncomputable def pages : List (List Op) := [page0,page1,page2]
theorem certified : Certified base pages :=
  ⟨by decide +kernel, .more check0 (.more check1 (.more check2 (.nil)))⟩
end Heavy.AllLow.R_580
namespace Heavy.AllLow.R_581
set_option maxHeartbeats 6000000
set_option maxRecDepth 16384
noncomputable def base : List Nat := [9024,17792,36352,38400,59392,61440]

noncomputable def page0 : List Op := [
  .enter 9250,
  .pay ⟨9,[0,2,0,0,0,2,1,1,2,2,3,1,2,4,3,3],2,7,[]⟩,
  .image [1,0,2,3,4,5,6,7,8,9,10,11,12,13,14,15] [9250],
  .image [0,1,2,3,5,4,6,7,8,9,10,11,12,13,14,15] [9249,9250],
  .image [0,1,2,3,4,5,6,7,8,13,14,11,12,9,10,15] [9233,9234,9249,9250],
  .image [0,2,1,3,4,5,6,7,8,9,10,11,12,13,14,15] [9234,9250,16914,16930],
  .image [0,1,2,4,3,5,6,7,8,9,10,11,12,13,14,15] [9233,9234,9236,16913,16914,16916],
  .image [0,1,3,2,4,5,6,7,8,9,10,11,12,13,14,15] [9225,9226,9236,9252,16905,16906,16916,16932],
  .image [0,2,1,3,4,5,6,7,8,9,10,11,12,13,14,15] [9221,16901],
  .image [0,1,2,4,3,5,6,7,8,9,10,11,12,13,14,15] [9256,16936],
  .enter 9312,
  .pay ⟨68,[0,0,0,0,0,24,24,12,12,13,25,10,10,31,19,20],12,56,[]⟩,
  .image [0,1,2,3,5,4,6,7,8,9,10,11,12,13,14,15] [9312],
  .image [0,1,2,3,4,5,6,7,8,13,14,11,12,9,10,15] [9296,9312],
  .image [0,1,2,3,4,5,7,6,8,10,9,11,12,14,13,15] [9296,16976],
  .image [0,1,2,4,3,5,6,7,8,9,10,11,12,13,14,15] [9296,9360,16976,17040],
  .image [0,1,3,2,4,5,6,7,8,9,10,11,12,13,14,15] [9288,9352,16968,17032],
  .image [0,2,1,3,4,5,6,7,8,9,10,11,12,13,14,15] [9284,16964],
  .image [1,0,2,3,4,5,6,7,8,9,10,11,12,13,14,15] [9282,16962],
  .enter 6336,
  .pay ⟨11,[0,0,0,0,0,0,3,3,3,3,3,3,3,3,3,3],2,9,[]⟩,
  .enter 32976,
  .pay ⟨25,[0,0,0,0,6,0,6,6,6,6,6,0,7,7,7,13],6,19,[]⟩,
  .image [0,1,2,4,3,5,6,7,8,9,10,11,12,13,14,15] [32976],
  .image [0,1,3,2,4,5,6,7,8,9,10,11,12,13,14,15] [32968],
  .image [0,2,1,3,4,5,6,7,8,9,10,11,12,13,14,15] [32964],
  .image [1,0,2,3,4,5,6,7,8,9,10,11,12,13,14,15] [32962],
  .image [0,1,2,3,5,4,6,7,8,9,10,11,12,13,14,15] [32976],
  .enter 6404,
  .pay ⟨62,[0,0,21,0,0,0,2,6,29,11,9,21,21,20,18,21],12,50,[]⟩,
  .image [0,2,1,3,4,5,6,7,8,9,10,11,12,13,14,15] [6404],
  .image [1,0,2,3,4,5,6,7,8,9,10,11,12,13,14,15] [6402],
  .image [0,1,3,2,4,5,6,7,8,9,10,11,12,13,14,15] [6404],
  .image [0,1,2,4,3,5,6,7,8,9,10,11,12,13,14,15] [6408],
  .image [0,1,2,3,5,4,6,7,8,9,10,11,12,13,14,15] [6416],
  .enter 8848,
  .enter 33044,
  .pay ⟨83,[0,0,12,0,12,0,6,18,24,24,18,6,17,29,23,35],24,65,[17488]⟩,
  .image [0,2,1,3,4,5,6,7,8,9,10,11,12,13,14,15] [33044],
  .image [1,0,2,3,4,5,6,7,8,9,10,11,12,13,14,15] [33042],
  .image [0,1,3,2,4,5,6,7,8,9,10,11,12,13,14,15] [33044],
  .image [0,1,2,5,4,3,6,7,8,9,10,11,12,13,14,15] [33048],
  .pay ⟨125,[0,0,0,0,0,0,11,19,30,42,38,19,31,42,38,50],45,99,[17488,33104]⟩,
  .image [0,1,2,4,3,5,6,7,8,9,10,11,12,13,14,15] [8848],
  .image [0,1,2,3,4,5,7,6,8,10,9,11,12,14,13,15] [8840],
  .image [0,1,3,2,4,5,6,7,8,9,10,11,12,13,14,15] [8840,17480],
  .enter 33044,
  .bundle [33057,33027,33033,33058,33064,33034] 33057 ⟨76,[12,12,12,12,12,12,12,12,24,17,17,14,14,23,23,28],0,64,[]⟩,
  .enter 6464,
  .pay ⟨314,[0,0,0,0,0,0,72,26,98,72,95,69,69,72,95,138],78,236,[]⟩,
  .image [0,1,2,3,4,5,7,6,8,10,9,11,12,14,13,15] [6464],
  .enter 33029,
  .enter 33864,
  .pay ⟨535,[0,0,54,51,54,0,87,70,160,144,178,57,108,144,127,219],159,433,[]⟩,
  .image [0,1,2,3,4,5,6,7,8,13,14,11,12,9,10,15] [33864],
  .image [0,3,2,1,4,5,6,7,8,9,10,11,12,13,14,15] [33864,49224],
  .image [0,1,2,3,4,5,7,6,8,10,9,11,12,14,13,15] [33858,33864,49218,49224],
  .image [0,1,2,5,4,3,6,7,8,9,10,11,12,13,14,15] [33416,33864,41096,49224],
  .enter 11268,
  .pay ⟨569,[67,49,139,49,67,49,76,76,188,139,166,140,89,166,139,175],54,467,[]⟩,
  .image [0,1,2,3,4,5,6,7,8,13,14,11,12,9,10,15] [11268],
  .enter 35008,
  .pay ⟨18,[0,0,0,0,0,0,4,4,8,5,5,4,2,5,5,6],4,14,[]⟩,
  .image [0,1,2,3,4,5,6,7,8,9,10,12,11,13,14,15] [35008],
  .bundle [33048,33042,33072] 33048 ⟨79,[13,13,13,13,13,13,13,13,26,20,20,13,14,20,20,27],0,73,[]⟩
]
noncomputable def out0 : List Frame := [⟨[33029,33044],[],[37056,35008,18948,11268,33440,33888,41120,49248,33410,33416,41090,41096,33858,49218,49224,33864,6528,6464,33057,33027,33033,33058,33064,33034,8836,17476,17480,8840,8848,6432,6416,6408,6401,6402,6404,32992,32961,32962,32964,32968,32976,6336,9281,16961,9282,16962,9284,9348,16964,17028,9288,9352,16968,17032,17040,9360,16976,16992,9296,9312,9264,16944,9219,16899,9221,9222,9240,9256,16901,16902,16920,16936,9225,9226,9228,16905,16906,16908,9236,9252,16916,16932,16913,16914,16929,16930,9233,9234,9249,9250],[33048,33042,33072]⟩,⟨[33044],[],[6528,6464,33057,33027,33033,33058,33064,33034,8836,17476,17480,8840,8848,6432,6416,6408,6401,6402,6404,32992,32961,32962,32964,32968,32976,6336,9281,16961,9282,16962,9284,9348,16964,17028,9288,9352,16968,17032,17040,9360,16976,16992,9296,9312,9264,16944,9219,16899,9221,9222,9240,9256,16901,16902,16920,16936,9225,9226,9228,16905,16906,16908,9236,9252,16916,16932,16913,16914,16929,16930,9233,9234,9249,9250],[33029]⟩,⟨[],[],[8836,17476,17480,8840,8848,6432,6416,6408,6401,6402,6404,32992,32961,32962,32964,32968,32976,6336,9281,16961,9282,16962,9284,9348,16964,17028,9288,9352,16968,17032,17040,9360,16976,16992,9296,9312,9264,16944,9219,16899,9221,9222,9240,9256,16901,16902,16920,16936,9225,9226,9228,16905,16906,16908,9236,9252,16916,16932,16913,16914,16929,16930,9233,9234,9249,9250],[33044]⟩]
theorem check0 : run base page0 [initial] = some out0 := by decide +kernel

noncomputable def page1 : List Op := [
  .pay ⟨77,[4,0,8,0,4,0,9,9,26,21,21,8,16,21,21,32],27,66,[]⟩,
  .image [0,1,4,3,2,5,6,7,8,9,10,11,12,13,14,15] [33029],
  .image [1,0,2,3,4,5,6,7,8,9,10,11,12,13,14,15] [33029,33041],
  .image [0,3,2,1,4,5,6,7,8,9,10,11,12,13,14,15] [33030,33042],
  .image [0,1,2,5,4,3,6,7,8,9,10,11,12,13,14,15] [33036,33048],
  .pay ⟨17,[0,0,0,0,0,0,2,2,4,4,4,2,5,7,7,7],6,13,[]⟩,
  .image [0,2,1,3,4,5,6,7,8,9,10,11,12,13,14,15] [33044],
  .image [0,1,2,4,3,5,6,7,8,9,10,11,12,13,14,15] [33042,33044],
  .image [1,0,2,3,4,5,6,7,8,9,10,11,12,13,14,15] [33034,33042],
  .image [0,1,3,2,4,5,6,7,8,9,10,11,12,13,14,15] [33033,33034,33044],
  .image [0,1,2,3,5,4,6,7,8,9,10,11,12,13,14,15] [33041,33042,33044,33048],
  .image [0,2,1,3,4,5,6,7,8,9,10,11,12,13,14,15] [33029],
  .image [0,1,2,4,3,5,6,7,8,9,10,11,12,13,14,15] [33064],
  .pay ⟨25,[0,0,0,0,0,0,3,3,6,6,6,3,7,10,10,10],9,19,[]⟩
]
noncomputable def out1 : List Frame := []
theorem check1 : run base page1 out0 = some out1 := by decide +kernel

noncomputable def pages : List (List Op) := [page0,page1]
theorem certified : Certified base pages :=
  ⟨by decide +kernel, .more check0 (.more check1 (.nil))⟩
end Heavy.AllLow.R_581
namespace Heavy.AllLow.R_582
set_option maxHeartbeats 6000000
set_option maxRecDepth 16384
noncomputable def base : List Nat := [9024,21120,27648,36352,39168,61440]

noncomputable def page0 : List Op := [
  .pay ⟨119,[0,0,0,0,0,0,19,12,19,31,31,31,43,50,43,31],26,93,[]⟩
]
noncomputable def out0 : List Frame := []
theorem check0 : run base page0 [initial] = some out0 := by decide +kernel

noncomputable def pages : List (List Op) := [page0]
theorem certified : Certified base pages :=
  ⟨by decide +kernel, .more check0 (.nil)⟩
end Heavy.AllLow.R_582
namespace Heavy.AllLow.R_583
set_option maxHeartbeats 6000000
set_option maxRecDepth 16384
noncomputable def base : List Nat := [9024,21568,36352,42112,51456,61440]

noncomputable def page0 : List Op := [
  .pay ⟨16,[0,0,0,0,0,0,5,3,2,4,5,2,5,5,5,7],4,12,[]⟩
]
noncomputable def out0 : List Frame := []
theorem check0 : run base page0 [initial] = some out0 := by decide +kernel

noncomputable def pages : List (List Op) := [page0]
theorem certified : Certified base pages :=
  ⟨by decide +kernel, .more check0 (.nil)⟩
end Heavy.AllLow.R_583
namespace Heavy.AllLow.R_584
set_option maxHeartbeats 6000000
set_option maxRecDepth 16384
noncomputable def base : List Nat := [9024,22592,36096,36352,57472,61440]

noncomputable def page0 : List Op := [
  .pay ⟨11,[0,0,0,0,0,0,3,0,3,3,3,4,2,4,2,5],3,8,[]⟩
]
noncomputable def out0 : List Frame := []
theorem check0 : run base page0 [initial] = some out0 := by decide +kernel

noncomputable def pages : List (List Op) := [page0]
theorem certified : Certified base pages :=
  ⟨by decide +kernel, .more check0 (.nil)⟩
end Heavy.AllLow.R_584
namespace Heavy.AllLow.R_585
set_option maxHeartbeats 6000000
set_option maxRecDepth 16384
noncomputable def base : List Nat := [9024,26752,36096,36352,49248,61440]

noncomputable def page0 : List Op := [
  .pay ⟨170,[0,0,0,0,0,12,61,12,49,49,49,61,6,67,30,67],42,128,[]⟩
]
noncomputable def out0 : List Frame := []
theorem check0 : run base page0 [initial] = some out0 := by decide +kernel

noncomputable def pages : List (List Op) := [page0]
theorem certified : Certified base pages :=
  ⟨by decide +kernel, .more check0 (.nil)⟩
end Heavy.AllLow.R_585
namespace Heavy.AllLow.R_586
set_option maxHeartbeats 6000000
set_option maxRecDepth 16384
noncomputable def base : List Nat := [9024,33888,36352,45184,51456,61440]

noncomputable def page0 : List Op := [
  .pay ⟨4,[0,0,0,0,0,1,1,0,1,1,1,1,1,1,1,2],1,3,[]⟩
]
noncomputable def out0 : List Frame := []
theorem check0 : run base page0 [initial] = some out0 := by decide +kernel

noncomputable def pages : List (List Op) := [page0]
theorem certified : Certified base pages :=
  ⟨by decide +kernel, .more check0 (.nil)⟩
end Heavy.AllLow.R_586
namespace Heavy.AllLow.R_587
set_option maxHeartbeats 6000000
set_option maxRecDepth 16384
noncomputable def base : List Nat := [9024,36352,36960,42112,51456,61440]

noncomputable def page0 : List Op := [
  .pay ⟨4,[0,0,0,0,0,1,1,0,1,1,1,1,1,1,1,2],1,3,[]⟩
]
noncomputable def out0 : List Frame := []
theorem check0 : run base page0 [initial] = some out0 := by decide +kernel

noncomputable def pages : List (List Op) := [page0]
theorem certified : Certified base pages :=
  ⟨by decide +kernel, .more check0 (.nil)⟩
end Heavy.AllLow.R_587
namespace Heavy.AllLow.R_588
set_option maxHeartbeats 6000000
set_option maxRecDepth 16384
noncomputable def base : List Nat := [9088,9312,21760,36352,59392,61440]

noncomputable def page0 : List Op := [
  .pay ⟨77,[0,0,0,0,0,23,23,12,15,15,26,13,13,35,23,23],16,61,[]⟩
]
noncomputable def out0 : List Frame := []
theorem check0 : run base page0 [initial] = some out0 := by decide +kernel

noncomputable def pages : List (List Op) := [page0]
theorem certified : Certified base pages :=
  ⟨by decide +kernel, .more check0 (.nil)⟩
end Heavy.AllLow.R_588
namespace Heavy.AllLow.R_589
set_option maxHeartbeats 6000000
set_option maxRecDepth 16384
noncomputable def base : List Nat := [9088,9600,33120,50688,59392,61440]

noncomputable def page0 : List Op := [
  .pay ⟨86,[0,0,0,0,0,8,8,27,35,27,27,0,0,27,27,35],24,62,[]⟩
]
noncomputable def out0 : List Frame := []
theorem check0 : run base page0 [initial] = some out0 := by decide +kernel

noncomputable def pages : List (List Op) := [page0]
theorem certified : Certified base pages :=
  ⟨by decide +kernel, .more check0 (.nil)⟩
end Heavy.AllLow.R_589
namespace Heavy.AllLow.R_590
set_option maxHeartbeats 6000000
set_option maxRecDepth 16384
noncomputable def base : List Nat := [9088,16992,21760,36352,59392,61440]

noncomputable def page0 : List Op := [
  .pay ⟨84,[0,0,0,0,0,22,22,9,22,31,22,22,13,22,35,22],18,66,[]⟩
]
noncomputable def out0 : List Frame := []
theorem check0 : run base page0 [initial] = some out0 := by decide +kernel

noncomputable def pages : List (List Op) := [page0]
theorem certified : Certified base pages :=
  ⟨by decide +kernel, .more check0 (.nil)⟩
end Heavy.AllLow.R_590
namespace Heavy.AllLow.R_591
set_option maxHeartbeats 6000000
set_option maxRecDepth 16384
noncomputable def base : List Nat := [9088,21760,33984,36352,59392,61440]

noncomputable def page0 : List Op := [
  .enter 16992,
  .pay ⟨125,[0,0,0,0,0,24,24,26,26,26,27,24,24,47,48,48],27,98,[]⟩,
  .image [0,1,2,3,5,4,6,7,8,9,10,11,12,13,14,15] [16992],
  .image [0,1,2,4,3,5,6,7,8,9,10,11,12,13,14,15] [16976],
  .image [0,1,3,2,4,5,6,7,8,9,10,11,12,13,14,15] [16968],
  .image [0,2,1,3,4,5,6,7,8,9,10,11,12,13,14,15] [16964],
  .image [1,0,2,3,4,5,6,7,8,9,10,11,12,13,14,15] [16962],
  .enter 9240,
  .pay ⟨194,[0,0,0,53,53,0,12,43,31,31,67,24,36,89,60,72],38,156,[]⟩,
  .image [0,1,3,2,4,5,6,7,8,9,10,11,12,13,14,15] [9240],
  .image [0,1,2,3,5,4,6,7,8,9,10,11,12,13,14,15] [9236,9240],
  .image [0,2,1,3,4,5,6,7,8,9,10,11,12,13,14,15] [9236,9252],
  .image [0,1,2,4,3,5,6,7,8,9,10,11,12,13,14,15] [9234,9236,9256],
  .image [1,0,2,3,4,5,6,7,8,9,10,11,12,13,14,15] [9226,9234,9250],
  .image [0,1,3,2,4,5,6,7,8,9,10,11,12,13,14,15] [9225,9226],
  .image [0,2,1,3,4,5,6,7,8,9,10,11,12,13,14,15] [9221],
  .enter 33033,
  .pay ⟨818,[111,0,0,111,0,0,87,161,185,146,159,102,222,326,252,411],222,596,[]⟩,
  .image [1,0,2,3,4,5,6,7,8,9,10,11,12,13,14,15] [33033],
  .image [0,1,3,2,4,5,6,7,8,9,10,11,12,13,14,15] [33033,33034],
  .image [0,2,1,3,4,5,6,7,8,9,10,11,12,13,14,15] [33029,33034],
  .image [0,1,2,4,3,5,6,7,8,9,10,11,12,13,14,15] [33033,33034,33036],
  .image [0,1,2,3,5,4,6,7,8,9,10,11,12,13,14,15] [33041,33042,33044],
  .image [0,1,3,2,4,5,6,7,8,9,10,11,12,13,14,15] [33044,33060],
  .image [0,1,2,4,3,5,6,7,8,9,10,11,12,13,14,15] [33064],
  .enter 6276,
  .pay ⟨89,[0,0,23,0,0,0,5,28,23,23,28,23,23,23,23,28],15,74,[]⟩,
  .image [0,2,1,3,4,5,6,7,8,9,10,11,12,13,14,15] [6276],
  .image [1,0,2,3,4,5,6,7,8,9,10,11,12,13,14,15] [6274],
  .image [0,1,3,2,4,5,6,7,8,9,10,11,12,13,14,15] [6276],
  .image [0,1,2,4,3,5,6,7,8,9,10,11,12,13,14,15] [6280],
  .image [0,1,2,3,5,4,6,7,8,9,10,11,12,13,14,15] [6288],
  .pay ⟨259,[0,0,0,0,0,0,26,52,46,52,59,52,64,109,90,122],91,194,[6464]⟩
]
noncomputable def out0 : List Frame := []
theorem check0 : run base page0 [initial] = some out0 := by decide +kernel

noncomputable def pages : List (List Op) := [page0]
theorem certified : Certified base pages :=
  ⟨by decide +kernel, .more check0 (.nil)⟩
end Heavy.AllLow.R_591
namespace Heavy.AllLow.R_592
set_option maxHeartbeats 6000000
set_option maxRecDepth 16384
noncomputable def base : List Nat := [9088,27648,35008,36352,53504,61440]

noncomputable def page0 : List Op := [
  .pay ⟨68,[0,0,0,0,0,0,12,15,13,15,12,14,25,25,25,27],16,52,[]⟩
]
noncomputable def out0 : List Frame := []
theorem check0 : run base page0 [initial] = some out0 := by decide +kernel

noncomputable def pages : List (List Op) := [page0]
theorem certified : Certified base pages :=
  ⟨by decide +kernel, .more check0 (.nil)⟩
end Heavy.AllLow.R_592
namespace Heavy.AllLow.R_593
set_option maxHeartbeats 6000000
set_option maxRecDepth 16384
noncomputable def base : List Nat := [9088,27648,36352,39168,49344,61440]

noncomputable def page0 : List Op := [
  .pay ⟨135,[0,0,0,0,0,0,6,29,23,23,37,37,37,60,57,43],32,103,[]⟩
]
noncomputable def out0 : List Frame := []
theorem check0 : run base page0 [initial] = some out0 := by decide +kernel

noncomputable def pages : List (List Op) := [page0]
theorem certified : Certified base pages :=
  ⟨by decide +kernel, .more check0 (.nil)⟩
end Heavy.AllLow.R_593
namespace Heavy.AllLow.R_594
set_option maxHeartbeats 6000000
set_option maxRecDepth 16384
noncomputable def base : List Nat := [9088,29696,33984,36352,51456,61440]

noncomputable def page0 : List Op := [
  .pay ⟨115,[0,0,0,0,0,0,21,25,19,25,27,21,42,46,42,42],27,88,[]⟩
]
noncomputable def out0 : List Frame := []
theorem check0 : run base page0 [initial] = some out0 := by decide +kernel

noncomputable def pages : List (List Op) := [page0]
theorem certified : Certified base pages :=
  ⟨by decide +kernel, .more check0 (.nil)⟩
end Heavy.AllLow.R_594
namespace Heavy.AllLow.R_595
set_option maxHeartbeats 6000000
set_option maxRecDepth 16384
noncomputable def base : List Nat := [9088,30720,36096,36352,49344,61440]

noncomputable def page0 : List Op := [
  .pay ⟨55,[0,0,0,0,0,0,4,17,13,13,13,13,13,26,17,17],12,43,[]⟩
]
noncomputable def out0 : List Frame := []
theorem check0 : run base page0 [initial] = some out0 := by decide +kernel

noncomputable def pages : List (List Op) := [page0]
theorem certified : Certified base pages :=
  ⟨by decide +kernel, .more check0 (.nil)⟩
end Heavy.AllLow.R_595
namespace Heavy.AllLow.R_596
set_option maxHeartbeats 6000000
set_option maxRecDepth 16384
noncomputable def base : List Nat := [9088,33984,36352,41008,51456,61440]

noncomputable def page0 : List Op := [
  .pay ⟨304,[0,0,0,0,24,24,69,70,70,70,69,69,69,94,69,162],72,232,[]⟩
]
noncomputable def out0 : List Frame := []
theorem check0 : run base page0 [initial] = some out0 := by decide +kernel

noncomputable def pages : List (List Op) := [page0]
theorem certified : Certified base pages :=
  ⟨by decide +kernel, .more check0 (.nil)⟩
end Heavy.AllLow.R_596
namespace Heavy.AllLow.R_597
set_option maxHeartbeats 6000000
set_option maxRecDepth 16384
noncomputable def base : List Nat := [9088,36096,36352,41008,49344,61440]

noncomputable def page0 : List Op := [
  .pay ⟨170,[0,0,0,0,12,12,12,61,49,49,49,49,6,67,18,79],42,128,[]⟩
]
noncomputable def out0 : List Frame := []
theorem check0 : run base page0 [initial] = some out0 := by decide +kernel

noncomputable def pages : List (List Op) := [page0]
theorem certified : Certified base pages :=
  ⟨by decide +kernel, .more check0 (.nil)⟩
end Heavy.AllLow.R_597
namespace Heavy.AllLow.R_598
set_option maxHeartbeats 6000000
set_option maxRecDepth 16384
noncomputable def base : List Nat := [9228,10288,24768,41728,52224,61440]

noncomputable def page0 : List Op := [
  .pay ⟨43,[0,0,6,6,6,6,0,0,0,0,6,6,19,25,19,19],12,31,[]⟩
]
noncomputable def out0 : List Frame := []
theorem check0 : run base page0 [initial] = some out0 := by decide +kernel

noncomputable def pages : List (List Op) := [page0]
theorem certified : Certified base pages :=
  ⟨by decide +kernel, .more check0 (.nil)⟩
end Heavy.AllLow.R_598
namespace Heavy.AllLow.R_599
set_option maxHeartbeats 6000000
set_option maxRecDepth 16384
noncomputable def base : List Nat := [9228,17456,33984,34560,59392,61440]

noncomputable def page0 : List Op := [
  .pay ⟨32,[5,5,5,5,5,5,5,5,5,5,10,5,7,12,12,12],0,27,[]⟩
]
noncomputable def out0 : List Frame := []
theorem check0 : run base page0 [initial] = some out0 := by decide +kernel

noncomputable def pages : List (List Op) := [page0]
theorem certified : Certified base pages :=
  ⟨by decide +kernel, .more check0 (.nil)⟩
end Heavy.AllLow.R_599
