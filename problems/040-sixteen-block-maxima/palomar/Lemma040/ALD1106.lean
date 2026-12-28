module

public import Lemma040.Route

@[expose] public section

namespace Heavy.AllLow.R_1106
set_option maxHeartbeats 6000000
set_option maxRecDepth 16384
noncomputable def base : List Nat := [18976,24848,33600,33664,52224,61440]

noncomputable def page0 : List Op := [
  .enter 6408,
  .pay ⟨109,[0,0,0,17,29,12,5,24,46,29,12,29,17,29,41,29],22,87,[]⟩,
  .image [0,1,3,2,4,5,6,7,8,9,10,11,12,13,14,15] [6408],
  .image [0,1,2,3,5,4,6,7,9,8,12,13,10,11,14,15] [6404,6408],
  .image [0,2,1,3,4,5,6,7,8,9,10,11,12,13,14,15] [6404,9732],
  .image [1,0,2,3,4,5,6,7,8,9,10,11,12,13,14,15] [6402,9730],
  .enter 32824,
  .pay ⟨35,[0,0,0,7,7,7,4,4,8,8,7,7,7,7,14,15],6,29,[]⟩,
  .image [0,1,3,2,4,5,6,7,8,9,10,11,12,13,14,15] [32824],
  .image [0,2,1,3,4,5,6,7,8,9,10,11,12,13,14,15] [32820],
  .image [1,0,2,3,4,5,6,7,8,9,10,11,12,13,14,15] [32818],
  .bundle [5648,5408] 5648 ⟨183,[0,0,0,0,40,40,9,9,58,58,40,40,40,40,80,58],45,138,[]⟩,
  .enter 6416,
  .pay ⟨482,[0,0,0,0,155,60,36,36,192,97,0,145,120,155,180,157],110,372,[]⟩,
  .image [0,1,2,3,5,4,6,7,9,8,12,13,10,11,14,15] [6416],
  .enter 10432,
  .pay ⟨16,[0,0,0,0,1,1,4,4,6,6,1,5,1,5,4,6],4,12,[]⟩,
  .enter 16580,
  .pay ⟨38,[0,0,9,0,4,4,9,9,13,13,2,6,2,6,17,13],8,30,[]⟩,
  .image [0,2,1,3,4,5,6,7,8,9,10,11,12,13,14,15] [16580],
  .image [1,0,2,3,4,5,6,7,8,9,10,11,12,13,14,15] [16578],
  .image [0,1,3,2,4,5,6,7,8,9,10,11,12,13,14,15] [16580],
  .enter 10756,
  .pay ⟨13,[0,0,1,0,1,2,1,1,3,4,2,4,2,3,6,5],4,10,[]⟩,
  .image [0,1,2,3,5,4,6,7,9,8,12,13,10,11,14,15] [10756],
  .image [0,2,1,3,4,5,6,7,8,9,10,11,12,13,14,15] [10500,10756],
  .image [1,0,2,3,4,5,6,7,8,9,10,11,12,13,14,15] [10498,10754],
  .image [0,1,3,2,4,5,6,7,8,9,10,11,12,13,14,15] [10500,10756],
  .enter 16652,
  .enter 6464,
  .pay ⟨34,[0,0,0,0,2,2,7,2,9,9,7,9,7,7,16,14],9,25,[]⟩,
  .image [0,1,2,3,4,5,7,6,8,9,10,11,12,13,14,15] [6464],
  .pay ⟨157,[0,0,0,0,20,20,11,11,42,42,20,40,20,40,80,62],55,122,[]⟩,
  .image [0,2,1,3,4,5,6,7,8,9,10,11,12,13,14,15] [16652],
  .image [0,1,2,3,5,4,6,7,9,8,12,13,10,11,14,15] [16650,16652],
  .image [1,0,2,3,4,5,6,7,8,9,10,11,12,13,14,15] [16650,16906],
  .image [0,1,3,2,4,5,6,7,8,9,10,11,12,13,14,15] [16649,16650,16905,16906],
  .image [0,2,1,3,4,5,6,7,8,9,10,11,12,13,14,15] [16645,16901],
  .enter 6672,
  .pay ⟨224,[0,0,0,0,45,45,12,12,69,69,5,50,45,90,95,74],60,169,[16592,20672]⟩,
  .image [0,1,2,3,5,4,6,7,9,8,12,13,10,11,14,15] [6672],
  .enter 9744,
  .pay ⟨569,[0,0,0,0,95,190,62,62,124,219,95,190,40,135,230,164],120,449,[]⟩,
  .image [0,1,2,3,5,4,6,7,9,8,12,13,10,11,14,15] [9744],
  .enter 16592,
  .pay ⟨34,[0,0,0,0,11,3,8,8,11,11,2,5,2,5,15,12],8,26,[]⟩,
  .image [0,1,2,3,5,4,6,7,9,8,12,13,10,11,14,15] [16592],
  .pay ⟨90,[0,0,0,0,7,7,11,11,29,29,11,18,11,18,36,44],32,69,[]⟩
]
noncomputable def out0 : List Frame := []
theorem check0 : run base page0 [initial] = some out0 := by decide +kernel

noncomputable def pages : List (List Op) := [page0]
theorem certified : Certified base pages :=
  ⟨by decide +kernel, .more check0 (.nil)⟩
end Heavy.AllLow.R_1106
namespace Heavy.AllLow.R_1107
set_option maxHeartbeats 6000000
set_option maxRecDepth 16384
noncomputable def base : List Nat := [18976,33600,33664,41008,52224,61440]

noncomputable def page0 : List Op := [
  .pay ⟨39,[0,0,0,0,10,10,0,10,10,10,10,10,0,10,10,20],9,30,[]⟩
]
noncomputable def out0 : List Frame := []
theorem check0 : run base page0 [initial] = some out0 := by decide +kernel

noncomputable def pages : List (List Op) := [page0]
theorem certified : Certified base pages :=
  ⟨by decide +kernel, .more check0 (.nil)⟩
end Heavy.AllLow.R_1107
namespace Heavy.AllLow.R_1108
set_option maxHeartbeats 6000000
set_option maxRecDepth 16384
noncomputable def base : List Nat := [19072,19712,36352,41344,49248,61440]

noncomputable def page0 : List Op := [
  .pay ⟨36,[0,0,0,0,0,4,4,7,7,7,7,14,10,10,14,14],8,28,[]⟩
]
noncomputable def out0 : List Frame := []
theorem check0 : run base page0 [initial] = some out0 := by decide +kernel

noncomputable def pages : List (List Op) := [page0]
theorem certified : Certified base pages :=
  ⟨by decide +kernel, .more check0 (.nil)⟩
end Heavy.AllLow.R_1108
namespace Heavy.AllLow.R_1109
set_option maxHeartbeats 6000000
set_option maxRecDepth 16384
noncomputable def base : List Nat := [19072,20800,33984,34560,59392,61440]

noncomputable def page0 : List Op := [
  .pay ⟨30,[0,0,0,0,0,0,6,6,6,6,11,6,6,11,12,11],7,23,[]⟩
]
noncomputable def out0 : List Frame := []
theorem check0 : run base page0 [initial] = some out0 := by decide +kernel

noncomputable def pages : List (List Op) := [page0]
theorem certified : Certified base pages :=
  ⟨by decide +kernel, .more check0 (.nil)⟩
end Heavy.AllLow.R_1109
namespace Heavy.AllLow.R_1110
set_option maxHeartbeats 6000000
set_option maxRecDepth 16384
noncomputable def base : List Nat := [19072,21536,33984,34560,59392,61440]

noncomputable def page0 : List Op := [
  .pay ⟨134,[0,0,0,0,0,26,26,27,26,27,52,27,26,26,53,52],29,105,[]⟩
]
noncomputable def out0 : List Frame := []
theorem check0 : run base page0 [initial] = some out0 := by decide +kernel

noncomputable def pages : List (List Op) := [page0]
theorem certified : Certified base pages :=
  ⟨by decide +kernel, .more check0 (.nil)⟩
end Heavy.AllLow.R_1110
namespace Heavy.AllLow.R_1111
set_option maxHeartbeats 6000000
set_option maxRecDepth 16384
noncomputable def base : List Nat := [19200,33072,33216,45568,52224,61440]

noncomputable def page0 : List Op := [
  .pay ⟨106,[0,0,0,0,7,7,7,7,46,32,0,32,32,32,32,46],28,78,[]⟩
]
noncomputable def out0 : List Frame := []
theorem check0 : run base page0 [initial] = some out0 := by decide +kernel

noncomputable def pages : List (List Op) := [page0]
theorem certified : Certified base pages :=
  ⟨by decide +kernel, .more check0 (.nil)⟩
end Heavy.AllLow.R_1111
namespace Heavy.AllLow.R_1112
set_option maxHeartbeats 6000000
set_option maxRecDepth 16384
noncomputable def base : List Nat := [19488,33984,34560,36912,59392,61440]

noncomputable def page0 : List Op := [
  .pay ⟨78,[0,0,0,0,20,20,9,9,11,11,20,20,20,20,20,40],18,60,[]⟩
]
noncomputable def out0 : List Frame := []
theorem check0 : run base page0 [initial] = some out0 := by decide +kernel

noncomputable def pages : List (List Op) := [page0]
theorem certified : Certified base pages :=
  ⟨by decide +kernel, .more check0 (.nil)⟩
end Heavy.AllLow.R_1112
namespace Heavy.AllLow.R_1113
set_option maxHeartbeats 6000000
set_option maxRecDepth 16384
noncomputable def base : List Nat := [19488,35200,36352,41008,49472,61440]

noncomputable def page0 : List Op := [
  .pay ⟨39,[0,0,0,0,10,10,9,0,9,10,10,10,1,11,10,20],9,30,[]⟩
]
noncomputable def out0 : List Frame := []
theorem check0 : run base page0 [initial] = some out0 := by decide +kernel

noncomputable def pages : List (List Op) := [page0]
theorem certified : Certified base pages :=
  ⟨by decide +kernel, .more check0 (.nil)⟩
end Heavy.AllLow.R_1113
namespace Heavy.AllLow.R_1114
set_option maxHeartbeats 6000000
set_option maxRecDepth 16384
noncomputable def base : List Nat := [19584,21024,33472,36352,57600,61440]

noncomputable def page0 : List Op := [
  .pay ⟨44,[0,0,0,0,0,8,9,9,2,17,9,9,14,8,17,17],10,34,[]⟩
]
noncomputable def out0 : List Frame := []
theorem check0 : run base page0 [initial] = some out0 := by decide +kernel

noncomputable def pages : List (List Op) := [page0]
theorem certified : Certified base pages :=
  ⟨by decide +kernel, .more check0 (.nil)⟩
end Heavy.AllLow.R_1114
namespace Heavy.AllLow.R_1115
set_option maxHeartbeats 6000000
set_option maxRecDepth 16384
noncomputable def base : List Nat := [19584,21056,34912,36352,57600,61440]

noncomputable def page0 : List Op := [
  .pay ⟨49,[0,0,0,0,0,11,12,1,1,12,12,23,12,12,13,23],13,36,[]⟩
]
noncomputable def out0 : List Frame := []
theorem check0 : run base page0 [initial] = some out0 := by decide +kernel

noncomputable def pages : List (List Op) := [page0]
theorem certified : Certified base pages :=
  ⟨by decide +kernel, .more check0 (.nil)⟩
end Heavy.AllLow.R_1115
namespace Heavy.AllLow.R_1116
set_option maxHeartbeats 6000000
set_option maxRecDepth 16384
noncomputable def base : List Nat := [19584,34912,36352,37008,57600,61440]

noncomputable def page0 : List Op := [
  .pay ⟨345,[0,0,0,0,75,29,29,79,12,75,79,108,138,75,79,179],87,258,[]⟩
]
noncomputable def out0 : List Frame := []
theorem check0 : run base page0 [initial] = some out0 := by decide +kernel

noncomputable def pages : List (List Op) := [page0]
theorem certified : Certified base pages :=
  ⟨by decide +kernel, .more check0 (.nil)⟩
end Heavy.AllLow.R_1116
namespace Heavy.AllLow.R_1117
set_option maxHeartbeats 6000000
set_option maxRecDepth 16384
noncomputable def base : List Nat := [19712,21056,26752,33664,36352,61440]

noncomputable def page0 : List Op := [
  .pay ⟨145,[0,0,0,0,0,0,4,25,25,54,50,50,33,29,54,54],37,108,[]⟩
]
noncomputable def out0 : List Frame := []
theorem check0 : run base page0 [initial] = some out0 := by decide +kernel

noncomputable def pages : List (List Op) := [page0]
theorem certified : Certified base pages :=
  ⟨by decide +kernel, .more check0 (.nil)⟩
end Heavy.AllLow.R_1117
namespace Heavy.AllLow.R_1118
set_option maxHeartbeats 6000000
set_option maxRecDepth 16384
noncomputable def base : List Nat := [19712,25216,33168,36352,49248,61440]

noncomputable def page0 : List Op := [
  .pay ⟨34,[0,0,0,0,7,3,3,7,7,7,7,7,11,11,14,14],6,28,[]⟩
]
noncomputable def out0 : List Frame := []
theorem check0 : run base page0 [initial] = some out0 := by decide +kernel

noncomputable def pages : List (List Op) := [page0]
theorem certified : Certified base pages :=
  ⟨by decide +kernel, .more check0 (.nil)⟩
end Heavy.AllLow.R_1118
namespace Heavy.AllLow.R_1119
set_option maxHeartbeats 6000000
set_option maxRecDepth 16384
noncomputable def base : List Nat := [19712,26752,33664,36352,49248,61440]

noncomputable def page0 : List Op := [
  .pay ⟨82,[0,0,0,0,0,7,7,20,20,27,27,27,7,7,34,34],21,61,[]⟩
]
noncomputable def out0 : List Frame := []
theorem check0 : run base page0 [initial] = some out0 := by decide +kernel

noncomputable def pages : List (List Op) := [page0]
theorem certified : Certified base pages :=
  ⟨by decide +kernel, .more check0 (.nil)⟩
end Heavy.AllLow.R_1119
namespace Heavy.AllLow.R_1120
set_option maxHeartbeats 6000000
set_option maxRecDepth 16384
noncomputable def base : List Nat := [19712,26752,33984,36352,41248,61440]

noncomputable def page0 : List Op := [
  .pay ⟨12,[0,0,0,0,0,1,2,2,1,3,5,3,3,4,3,6],3,9,[]⟩
]
noncomputable def out0 : List Frame := []
theorem check0 : run base page0 [initial] = some out0 := by decide +kernel

noncomputable def pages : List (List Op) := [page0]
theorem certified : Certified base pages :=
  ⟨by decide +kernel, .more check0 (.nil)⟩
end Heavy.AllLow.R_1120
namespace Heavy.AllLow.R_1121
set_option maxHeartbeats 6000000
set_option maxRecDepth 16384
noncomputable def base : List Nat := [19712,26752,33984,36352,49200,61440]

noncomputable def page0 : List Op := [
  .pay ⟨175,[0,0,0,0,15,15,37,39,2,37,76,41,37,39,56,89],45,130,[]⟩
]
noncomputable def out0 : List Frame := []
theorem check0 : run base page0 [initial] = some out0 := by decide +kernel

noncomputable def pages : List (List Op) := [page0]
theorem certified : Certified base pages :=
  ⟨by decide +kernel, .more check0 (.nil)⟩
end Heavy.AllLow.R_1121
namespace Heavy.AllLow.R_1122
set_option maxHeartbeats 6000000
set_option maxRecDepth 16384
noncomputable def base : List Nat := [19712,26752,34912,36352,49176,61440]

noncomputable def page0 : List Op := [
  .enter 6164,
  .bundle [9264,9296] 9264 ⟨2155,[0,0,278,143,421,289,289,556,56,261,317,884,421,699,898,693],429,1726,[]⟩,
  .enter 6153,
  .pay ⟨896,[129,0,129,129,129,119,119,129,76,81,157,329,258,258,334,329],104,716,[]⟩,
  .image [1,0,2,3,4,5,6,7,8,9,10,11,12,13,14,15] [6153],
  .enter 16932,
  .pay ⟨91,[0,0,18,8,17,17,8,9,17,17,25,34,17,17,34,32],15,76,[18435]⟩,
  .image [0,1,2,3,4,6,5,7,8,9,10,11,12,13,14,15] [16932],
  .enter 33156,
  .pay ⟨11,[0,0,2,2,2,2,2,2,2,2,2,4,2,2,4,4],1,10,[34819]⟩,
  .pay ⟨639,[0,0,89,46,129,66,66,123,40,63,103,292,129,169,249,215],172,507,[]⟩,
  .image [0,1,2,4,3,5,6,7,8,9,10,11,12,13,14,15] [6164],
  .image [0,2,1,3,4,5,6,7,8,9,10,11,12,13,14,15] [6156,6164],
  .image [0,1,2,5,6,3,4,8,7,12,13,14,9,10,11,15] [6154,6156,6162,6164],
  .image [1,0,2,3,4,5,6,7,8,9,10,11,12,13,14,15] [6154,6162,16930,16962],
  .bundle [9296,6224,16976,6168,6192,6216,16944,16968,16992,6184,16936,9264,9288,9256] 9296 ⟨87,[0,0,0,15,15,15,15,2,2,15,17,34,15,17,34,45],23,64,[]⟩,
  .enter 33156,
  .pay ⟨148,[0,0,26,13,13,17,17,26,26,27,27,44,39,39,52,70],26,122,[34819]⟩,
  .image [0,2,1,3,4,5,6,7,8,9,10,11,12,13,14,15] [33156],
  .image [1,0,2,3,4,5,6,7,8,9,10,11,12,13,14,15] [33154],
  .enter 33216,
  .pay ⟨98,[0,0,0,11,11,7,18,18,18,22,29,36,11,18,36,40],22,76,[]⟩,
  .image [0,1,2,3,4,6,5,7,8,9,10,11,12,13,14,15] [33216],
  .image [0,1,2,5,6,3,4,8,7,12,13,14,9,10,11,15] [33184,33216],
  .pay ⟨90,[0,0,0,7,7,7,7,11,11,11,22,40,11,22,40,36],32,69,[]⟩
]
noncomputable def out0 : List Frame := []
theorem check0 : run base page0 [initial] = some out0 := by decide +kernel

noncomputable def pages : List (List Op) := [page0]
theorem certified : Certified base pages :=
  ⟨by decide +kernel, .more check0 (.nil)⟩
end Heavy.AllLow.R_1122
namespace Heavy.AllLow.R_1123
set_option maxHeartbeats 6000000
set_option maxRecDepth 16384
noncomputable def base : List Nat := [19712,34840,36352,41344,49248,61440]

noncomputable def page0 : List Op := [
  .pay ⟨237,[0,0,0,18,18,27,27,55,55,55,55,73,28,83,55,128],54,183,[]⟩
]
noncomputable def out0 : List Frame := []
theorem check0 : run base page0 [initial] = some out0 := by decide +kernel

noncomputable def pages : List (List Op) := [page0]
theorem certified : Certified base pages :=
  ⟨by decide +kernel, .more check0 (.nil)⟩
end Heavy.AllLow.R_1123
namespace Heavy.AllLow.R_1124
set_option maxHeartbeats 6000000
set_option maxRecDepth 16384
noncomputable def base : List Nat := [20800,25216,32992,35584,52224,61440]

noncomputable def page0 : List Op := [
  .pay ⟨154,[0,0,0,0,0,31,31,31,30,30,3,33,57,57,60,61],33,121,[]⟩
]
noncomputable def out0 : List Frame := []
theorem check0 : run base page0 [initial] = some out0 := by decide +kernel

noncomputable def pages : List (List Op) := [page0]
theorem certified : Certified base pages :=
  ⟨by decide +kernel, .more check0 (.nil)⟩
end Heavy.AllLow.R_1124
namespace Heavy.AllLow.R_1125
set_option maxHeartbeats 6000000
set_option maxRecDepth 16384
noncomputable def base : List Nat := [21536,32824,33984,34560,59392,61440]

noncomputable def page0 : List Op := [
  .pay ⟨26,[0,0,0,6,6,6,3,3,3,3,6,0,8,8,8,14],6,20,[]⟩
]
noncomputable def out0 : List Frame := []
theorem check0 : run base page0 [initial] = some out0 := by decide +kernel

noncomputable def pages : List (List Op) := [page0]
theorem certified : Certified base pages :=
  ⟨by decide +kernel, .more check0 (.nil)⟩
end Heavy.AllLow.R_1125
namespace Heavy.AllLow.R_1126
set_option maxHeartbeats 6000000
set_option maxRecDepth 16384
noncomputable def base : List Nat := [21568,26752,32992,36096,36352,61440]

noncomputable def page0 : List Op := [
  .pay ⟨286,[0,0,0,0,0,55,55,55,33,33,66,66,105,105,105,121],60,226,[]⟩
]
noncomputable def out0 : List Frame := []
theorem check0 : run base page0 [initial] = some out0 := by decide +kernel

noncomputable def pages : List (List Op) := [page0]
theorem certified : Certified base pages :=
  ⟨by decide +kernel, .more check0 (.nil)⟩
end Heavy.AllLow.R_1126
namespace Heavy.AllLow.R_1127
set_option maxHeartbeats 6000000
set_option maxRecDepth 16384
noncomputable def base : List Nat := [21632,25344,34112,35200,36352,61440]

noncomputable def page0 : List Op := [
  .pay ⟨107,[0,0,0,0,0,0,8,25,33,25,33,25,25,25,50,33],24,83,[]⟩
]
noncomputable def out0 : List Frame := []
theorem check0 : run base page0 [initial] = some out0 := by decide +kernel

noncomputable def pages : List (List Op) := [page0]
theorem certified : Certified base pages :=
  ⟨by decide +kernel, .more check0 (.nil)⟩
end Heavy.AllLow.R_1127
namespace Heavy.AllLow.R_1128
set_option maxHeartbeats 6000000
set_option maxRecDepth 16384
noncomputable def base : List Nat := [21632,33840,35008,36352,57600,61440]

noncomputable def page0 : List Op := [
  .pay ⟨83,[0,0,0,0,10,10,21,21,0,11,21,32,21,21,21,42],20,63,[]⟩
]
noncomputable def out0 : List Frame := []
theorem check0 : run base page0 [initial] = some out0 := by decide +kernel

noncomputable def pages : List (List Op) := [page0]
theorem certified : Certified base pages :=
  ⟨by decide +kernel, .more check0 (.nil)⟩
end Heavy.AllLow.R_1128
namespace Heavy.AllLow.R_1129
set_option maxHeartbeats 6000000
set_option maxRecDepth 16384
noncomputable def base : List Nat := [21760,33072,33984,36352,59392,61440]

noncomputable def page0 : List Op := [
  .pay ⟨27,[0,0,0,0,7,7,3,3,7,4,7,4,7,7,7,14],6,21,[]⟩
]
noncomputable def out0 : List Frame := []
theorem check0 : run base page0 [initial] = some out0 := by decide +kernel

noncomputable def pages : List (List Op) := [page0]
theorem certified : Certified base pages :=
  ⟨by decide +kernel, .more check0 (.nil)⟩
end Heavy.AllLow.R_1129
namespace Heavy.AllLow.R_1130
set_option maxHeartbeats 6000000
set_option maxRecDepth 16384
noncomputable def base : List Nat := [22592,25856,33888,35200,36352,61440]

noncomputable def page0 : List Op := [
  .pay ⟨42,[0,0,0,0,0,7,7,8,8,3,10,11,15,15,15,18],9,33,[]⟩
]
noncomputable def out0 : List Frame := []
theorem check0 : run base page0 [initial] = some out0 := by decide +kernel

noncomputable def pages : List (List Op) := [page0]
theorem certified : Certified base pages :=
  ⟨by decide +kernel, .more check0 (.nil)⟩
end Heavy.AllLow.R_1130
namespace Heavy.AllLow.R_1131
set_option maxHeartbeats 6000000
set_option maxRecDepth 16384
noncomputable def base : List Nat := [22592,32880,36096,36352,57472,61440]

noncomputable def page0 : List Op := [
  .pay ⟨39,[0,0,0,0,10,10,10,0,0,10,10,10,10,10,10,20],9,30,[]⟩
]
noncomputable def out0 : List Frame := []
theorem check0 : run base page0 [initial] = some out0 := by decide +kernel

noncomputable def pages : List (List Op) := [page0]
theorem certified : Certified base pages :=
  ⟨by decide +kernel, .more check0 (.nil)⟩
end Heavy.AllLow.R_1131
namespace Heavy.AllLow.R_1132
set_option maxHeartbeats 6000000
set_option maxRecDepth 16384
noncomputable def base : List Nat := [24736,33472,34864,41728,52224,61440]

noncomputable def page0 : List Op := [
  .pay ⟨39,[0,0,0,0,10,10,10,10,0,10,0,10,10,10,10,20],9,30,[]⟩
]
noncomputable def out0 : List Frame := []
theorem check0 : run base page0 [initial] = some out0 := by decide +kernel

noncomputable def pages : List (List Op) := [page0]
theorem certified : Certified base pages :=
  ⟨by decide +kernel, .more check0 (.nil)⟩
end Heavy.AllLow.R_1132
namespace Heavy.AllLow.R_1133
set_option maxHeartbeats 6000000
set_option maxRecDepth 16384
noncomputable def base : List Nat := [24768,32880,35456,49920,52224,61440]

noncomputable def page0 : List Op := [
  .pay ⟨93,[0,0,0,0,12,12,23,23,11,23,11,23,12,23,34,46],24,69,[]⟩
]
noncomputable def out0 : List Frame := []
theorem check0 : run base page0 [initial] = some out0 := by decide +kernel

noncomputable def pages : List (List Op) := [page0]
theorem certified : Certified base pages :=
  ⟨by decide +kernel, .more check0 (.nil)⟩
end Heavy.AllLow.R_1133
namespace Heavy.AllLow.R_1134
set_option maxHeartbeats 6000000
set_option maxRecDepth 16384
noncomputable def base : List Nat := [24896,32880,35200,43520,52224,61440]

noncomputable def page0 : List Op := [
  .pay ⟨8,[0,0,0,0,1,1,2,2,2,1,1,3,1,2,2,4],2,6,[]⟩
]
noncomputable def out0 : List Frame := []
theorem check0 : run base page0 [initial] = some out0 := by decide +kernel

noncomputable def pages : List (List Op) := [page0]
theorem certified : Certified base pages :=
  ⟨by decide +kernel, .more check0 (.nil)⟩
end Heavy.AllLow.R_1134
namespace Heavy.AllLow.R_1135
set_option maxHeartbeats 6000000
set_option maxRecDepth 16384
noncomputable def base : List Nat := [24960,32920,33120,43520,52224,61440]

noncomputable def page0 : List Op := [
  .pay ⟨43,[0,0,0,6,6,6,6,6,6,0,0,0,19,19,19,25],12,31,[]⟩
]
noncomputable def out0 : List Frame := []
theorem check0 : run base page0 [initial] = some out0 := by decide +kernel

noncomputable def pages : List (List Op) := [page0]
theorem certified : Certified base pages :=
  ⟨by decide +kernel, .more check0 (.nil)⟩
end Heavy.AllLow.R_1135
namespace Heavy.AllLow.R_1136
set_option maxHeartbeats 6000000
set_option maxRecDepth 16384
noncomputable def base : List Nat := [24960,32992,34560,43520,52224,61440]

noncomputable def page0 : List Op := [
  .pay ⟨4,[0,0,0,0,0,1,1,1,1,1,1,1,0,1,1,2],1,3,[]⟩
]
noncomputable def out0 : List Frame := []
theorem check0 : run base page0 [initial] = some out0 := by decide +kernel

noncomputable def pages : List (List Op) := [page0]
theorem certified : Certified base pages :=
  ⟨by decide +kernel, .more check0 (.nil)⟩
end Heavy.AllLow.R_1136
namespace Heavy.AllLow.R_1137
set_option maxHeartbeats 6000000
set_option maxRecDepth 16384
noncomputable def base : List Nat := [25152,32880,36352,42112,51456,61440]

noncomputable def page0 : List Op := [
  .pay ⟨39,[0,0,0,0,10,10,10,0,0,10,10,10,10,10,10,20],9,30,[]⟩
]
noncomputable def out0 : List Frame := []
theorem check0 : run base page0 [initial] = some out0 := by decide +kernel

noncomputable def pages : List (List Op) := [page0]
theorem certified : Certified base pages :=
  ⟨by decide +kernel, .more check0 (.nil)⟩
end Heavy.AllLow.R_1137
namespace Heavy.AllLow.R_1138
set_option maxHeartbeats 6000000
set_option maxRecDepth 16384
noncomputable def base : List Nat := [25216,32920,35584,41056,52224,61440]

noncomputable def page0 : List Op := [
  .pay ⟨7,[0,0,0,1,1,0,0,1,1,1,0,1,3,3,3,4],2,5,[]⟩
]
noncomputable def out0 : List Frame := []
theorem check0 : run base page0 [initial] = some out0 := by decide +kernel

noncomputable def pages : List (List Op) := [page0]
theorem certified : Certified base pages :=
  ⟨by decide +kernel, .more check0 (.nil)⟩
end Heavy.AllLow.R_1138
namespace Heavy.AllLow.R_1139
set_option maxHeartbeats 6000000
set_option maxRecDepth 16384
noncomputable def base : List Nat := [25344,33072,33472,44032,52224,61440]

noncomputable def page0 : List Op := [
  .pay ⟨26,[0,0,0,0,3,3,3,3,6,6,7,7,4,7,7,14],6,20,[]⟩
]
noncomputable def out0 : List Frame := []
theorem check0 : run base page0 [initial] = some out0 := by decide +kernel

noncomputable def pages : List (List Op) := [page0]
theorem certified : Certified base pages :=
  ⟨by decide +kernel, .more check0 (.nil)⟩
end Heavy.AllLow.R_1139
namespace Heavy.AllLow.R_1140
set_option maxHeartbeats 6000000
set_option maxRecDepth 16384
noncomputable def base : List Nat := [25344,34112,35200,36352,49200,61440]

noncomputable def page0 : List Op := [
  .pay ⟨97,[0,0,0,0,8,8,13,13,26,26,26,26,13,26,34,47],24,73,[]⟩
]
noncomputable def out0 : List Frame := []
theorem check0 : run base page0 [initial] = some out0 := by decide +kernel

noncomputable def pages : List (List Op) := [page0]
theorem certified : Certified base pages :=
  ⟨by decide +kernel, .more check0 (.nil)⟩
end Heavy.AllLow.R_1140
namespace Heavy.AllLow.R_1141
set_option maxHeartbeats 6000000
set_option maxRecDepth 16384
noncomputable def base : List Nat := [26640,34912,35200,36352,36888,61440]

noncomputable def page0 : List Op := [
  .pay ⟨118,[0,0,0,35,35,6,6,6,6,6,6,53,35,35,35,53],30,88,[]⟩
]
noncomputable def out0 : List Frame := []
theorem check0 : run base page0 [initial] = some out0 := by decide +kernel

noncomputable def pages : List (List Op) := [page0]
theorem certified : Certified base pages :=
  ⟨by decide +kernel, .more check0 (.nil)⟩
end Heavy.AllLow.R_1141
namespace Heavy.AllLow.R_1142
set_option maxHeartbeats 6000000
set_option maxRecDepth 16384
noncomputable def base : List Nat := [26640,34912,35200,36352,49164,61440]

noncomputable def page0 : List Op := [
  .pay ⟨59,[9,9,10,10,9,10,10,10,10,10,10,21,10,19,20,22],0,50,[32787]⟩
]
noncomputable def out0 : List Frame := []
theorem check0 : run base page0 [initial] = some out0 := by decide +kernel

noncomputable def pages : List (List Op) := [page0]
theorem certified : Certified base pages :=
  ⟨by decide +kernel, .more check0 (.nil)⟩
end Heavy.AllLow.R_1142
namespace Heavy.AllLow.R_1143
set_option maxHeartbeats 6000000
set_option maxRecDepth 16384
noncomputable def base : List Nat := [26688,32844,35200,36352,49200,61440]

noncomputable def page0 : List Op := [
  .pay ⟨17,[0,0,3,3,2,2,3,2,2,2,2,4,5,5,7,9],3,14,[32835,34819]⟩
]
noncomputable def out0 : List Frame := []
theorem check0 : run base page0 [initial] = some out0 := by decide +kernel

noncomputable def pages : List (List Op) := [page0]
theorem certified : Certified base pages :=
  ⟨by decide +kernel, .more check0 (.nil)⟩
end Heavy.AllLow.R_1143
namespace Heavy.AllLow.R_1144
set_option maxHeartbeats 6000000
set_option maxRecDepth 16384
noncomputable def base : List Nat := [26688,32880,35584,41600,52224,61440]

noncomputable def page0 : List Op := [
  .pay ⟨63,[0,0,0,0,16,16,16,5,5,10,11,16,11,16,22,32],15,48,[]⟩
]
noncomputable def out0 : List Frame := []
theorem check0 : run base page0 [initial] = some out0 := by decide +kernel

noncomputable def pages : List (List Op) := [page0]
theorem certified : Certified base pages :=
  ⟨by decide +kernel, .more check0 (.nil)⟩
end Heavy.AllLow.R_1144
namespace Heavy.AllLow.R_1145
set_option maxHeartbeats 6000000
set_option maxRecDepth 16384
noncomputable def base : List Nat := [26752,32920,36096,36352,49248,61440]

noncomputable def page0 : List Op := [
  .pay ⟨55,[0,0,0,13,13,4,4,13,0,13,13,13,13,13,17,30],12,43,[]⟩
]
noncomputable def out0 : List Frame := []
theorem check0 : run base page0 [initial] = some out0 := by decide +kernel

noncomputable def pages : List (List Op) := [page0]
theorem certified : Certified base pages :=
  ⟨by decide +kernel, .more check0 (.nil)⟩
end Heavy.AllLow.R_1145
namespace Heavy.AllLow.R_1146
set_option maxHeartbeats 6000000
set_option maxRecDepth 16384
noncomputable def base : List Nat := [32775,32824,33216,38400,59392,61440]

noncomputable def page0 : List Op := [
  .pay ⟨1,[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1],1,1,[]⟩
]
noncomputable def out0 : List Frame := []
theorem check0 : run base page0 [initial] = some out0 := by decide +kernel

noncomputable def pages : List (List Op) := [page0]
theorem certified : Certified base pages :=
  ⟨by decide +kernel, .more check0 (.nil)⟩
end Heavy.AllLow.R_1146
namespace Heavy.AllLow.R_1147
set_option maxHeartbeats 6000000
set_option maxRecDepth 16384
noncomputable def base : List Nat := [32775,32824,33216,43520,52224,61440]

noncomputable def page0 : List Op := [
  .pay ⟨1,[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1],1,1,[]⟩
]
noncomputable def out0 : List Frame := []
theorem check0 : run base page0 [initial] = some out0 := by decide +kernel

noncomputable def pages : List (List Op) := [page0]
theorem certified : Certified base pages :=
  ⟨by decide +kernel, .more check0 (.nil)⟩
end Heavy.AllLow.R_1147
namespace Heavy.AllLow.R_1148
set_option maxHeartbeats 6000000
set_option maxRecDepth 16384
noncomputable def base : List Nat := [32775,32824,33216,50688,59392,61440]

noncomputable def page0 : List Op := [
  .pay ⟨57,[10,10,10,10,10,10,10,10,10,9,9,9,9,18,18,27],0,48,[]⟩
]
noncomputable def out0 : List Frame := []
theorem check0 : run base page0 [initial] = some out0 := by decide +kernel

noncomputable def pages : List (List Op) := [page0]
theorem certified : Certified base pages :=
  ⟨by decide +kernel, .more check0 (.nil)⟩
end Heavy.AllLow.R_1148
namespace Heavy.AllLow.R_1149
set_option maxHeartbeats 6000000
set_option maxRecDepth 16384
noncomputable def base : List Nat := [32775,32824,33984,34560,59392,61440]

noncomputable def page0 : List Op := [
  .pay ⟨29,[5,5,5,5,5,5,4,4,4,4,8,4,4,8,8,14],3,26,[]⟩
]
noncomputable def out0 : List Frame := []
theorem check0 : run base page0 [initial] = some out0 := by decide +kernel

noncomputable def pages : List (List Op) := [page0]
theorem certified : Certified base pages :=
  ⟨by decide +kernel, .more check0 (.nil)⟩
end Heavy.AllLow.R_1149
namespace Heavy.AllLow.R_1150
set_option maxHeartbeats 6000000
set_option maxRecDepth 16384
noncomputable def base : List Nat := [32775,32824,35584,41152,52224,61440]

noncomputable def page0 : List Op := [
  .pay ⟨29,[5,5,5,5,5,5,4,4,4,4,4,8,4,8,8,14],3,26,[]⟩
]
noncomputable def out0 : List Frame := []
theorem check0 : run base page0 [initial] = some out0 := by decide +kernel

noncomputable def pages : List (List Op) := [page0]
theorem certified : Certified base pages :=
  ⟨by decide +kernel, .more check0 (.nil)⟩
end Heavy.AllLow.R_1150
namespace Heavy.AllLow.R_1151
set_option maxHeartbeats 6000000
set_option maxRecDepth 16384
noncomputable def base : List Nat := [32775,32824,37056,41728,52224,61440]

noncomputable def page0 : List Op := [
  .pay ⟨1,[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1],1,1,[]⟩
]
noncomputable def out0 : List Frame := []
theorem check0 : run base page0 [initial] = some out0 := by decide +kernel

noncomputable def pages : List (List Op) := [page0]
theorem certified : Certified base pages :=
  ⟨by decide +kernel, .more check0 (.nil)⟩
end Heavy.AllLow.R_1151
