module

public import Lemma040.Route

@[expose] public section

namespace Heavy.AllLow.R_1152
set_option maxHeartbeats 6000000
set_option maxRecDepth 16384
noncomputable def base : List Nat := [32775,32824,41152,49920,52224,61440]

noncomputable def page0 : List Op := [
  .pay ⟨43,[8,8,8,8,8,8,6,6,6,6,6,6,9,15,15,19],0,37,[]⟩
]
noncomputable def out0 : List Frame := []
theorem check0 : run base page0 [initial] = some out0 := by decide +kernel

noncomputable def pages : List (List Op) := [page0]
theorem certified : Certified base pages :=
  ⟨by decide +kernel, .more check0 (.nil)⟩
end Heavy.AllLow.R_1152
namespace Heavy.AllLow.R_1153
set_option maxHeartbeats 6000000
set_option maxRecDepth 16384
noncomputable def base : List Nat := [32775,32824,49344,49920,52224,61440]

noncomputable def page0 : List Op := [
  .pay ⟨6,[1,1,1,1,1,1,1,1,1,1,1,1,1,1,2,3],0,5,[]⟩
]
noncomputable def out0 : List Frame := []
theorem check0 : run base page0 [initial] = some out0 := by decide +kernel

noncomputable def pages : List (List Op) := [page0]
theorem certified : Certified base pages :=
  ⟨by decide +kernel, .more check0 (.nil)⟩
end Heavy.AllLow.R_1153
namespace Heavy.AllLow.R_1154
set_option maxHeartbeats 6000000
set_option maxRecDepth 16384
noncomputable def base : List Nat := [32775,32920,32992,49920,52224,61440]

noncomputable def page0 : List Op := [
  .pay ⟨107,[20,20,20,15,15,15,15,30,15,15,15,15,27,27,42,47],0,92,[]⟩
]
noncomputable def out0 : List Frame := []
theorem check0 : run base page0 [initial] = some out0 := by decide +kernel

noncomputable def pages : List (List Op) := [page0]
theorem certified : Certified base pages :=
  ⟨by decide +kernel, .more check0 (.nil)⟩
end Heavy.AllLow.R_1154
namespace Heavy.AllLow.R_1155
set_option maxHeartbeats 6000000
set_option maxRecDepth 16384
noncomputable def base : List Nat := [32775,35200,36352,40984,49248,61440]

noncomputable def page0 : List Op := [
  .pay ⟨62,[11,11,11,9,9,9,9,9,9,9,9,18,9,18,18,29],6,56,[]⟩
]
noncomputable def out0 : List Frame := []
theorem check0 : run base page0 [initial] = some out0 := by decide +kernel

noncomputable def pages : List (List Op) := [page0]
theorem certified : Certified base pages :=
  ⟨by decide +kernel, .more check0 (.nil)⟩
end Heavy.AllLow.R_1155
namespace Heavy.AllLow.R_1156
set_option maxHeartbeats 6000000
set_option maxRecDepth 16384
noncomputable def base : List Nat := [32782,32880,33664,39936,59392,61440]

noncomputable def page0 : List Op := [
  .pay ⟨53,[0,9,9,9,9,9,9,9,9,9,13,13,13,13,13,26],0,44,[]⟩
]
noncomputable def out0 : List Frame := []
theorem check0 : run base page0 [initial] = some out0 := by decide +kernel

noncomputable def pages : List (List Op) := [page0]
theorem certified : Certified base pages :=
  ⟨by decide +kernel, .more check0 (.nil)⟩
end Heavy.AllLow.R_1156
namespace Heavy.AllLow.R_1157
set_option maxHeartbeats 6000000
set_option maxRecDepth 16384
noncomputable def base : List Nat := [32782,32880,33664,54272,59392,61440]

noncomputable def page0 : List Op := [
  .pay ⟨43,[0,7,7,7,7,7,7,7,7,7,7,7,8,8,15,22],7,36,[]⟩
]
noncomputable def out0 : List Frame := []
theorem check0 : run base page0 [initial] = some out0 := by decide +kernel

noncomputable def pages : List (List Op) := [page0]
theorem certified : Certified base pages :=
  ⟨by decide +kernel, .more check0 (.nil)⟩
end Heavy.AllLow.R_1157
namespace Heavy.AllLow.R_1158
set_option maxHeartbeats 6000000
set_option maxRecDepth 16384
noncomputable def base : List Nat := [32782,32880,33664,58368,59392,61440]

noncomputable def page0 : List Op := [
  .pay ⟨330,[45,62,62,62,62,62,62,62,62,62,48,48,48,99,99,144],0,285,[]⟩
]
noncomputable def out0 : List Frame := []
theorem check0 : run base page0 [initial] = some out0 := by decide +kernel

noncomputable def pages : List (List Op) := [page0]
theorem certified : Certified base pages :=
  ⟨by decide +kernel, .more check0 (.nil)⟩
end Heavy.AllLow.R_1158
namespace Heavy.AllLow.R_1159
set_option maxHeartbeats 6000000
set_option maxRecDepth 16384
noncomputable def base : List Nat := [32782,32880,34432,34560,59392,61440]

noncomputable def page0 : List Op := [
  .enter 34821,
  .pay ⟨307,[33,42,75,42,52,52,52,42,42,84,84,48,42,57,57,151],39,268,[]⟩,
  .image [0,2,1,3,4,5,6,7,8,9,10,11,12,13,14,15] [34821],
  .image [0,1,2,3,4,5,6,11,12,13,14,7,8,9,10,15] [34819,34821],
  .image [0,4,5,6,1,2,3,7,8,9,10,11,12,13,14,15] [32899,32901,34819,34821],
  .image [0,1,2,3,4,5,6,8,7,9,10,12,11,13,14,15] [32899,32901,32913,32929,34819,34821,34833,34849],
  .image [0,1,3,2,4,5,6,7,8,9,10,11,12,13,14,15] [32901,33029,34821,36869],
  .image [0,1,2,3,4,6,5,7,8,9,10,11,12,13,14,15] [32929,33057,34849,36897],
  .bundle [9284,8772,9236,9252,9282,9288,17476,8724,8740,8770,8776,9234,9240,9250,9256,16964,17428,17444,17474,17480,8722,8728,8738,8744,16916,16932,16962,16968,17426,17432,17442,17448,16914,16920,16930,16936] 9284 ⟨153,[0,30,30,30,30,30,30,20,20,40,40,20,20,40,40,70],13,130,[]⟩,
  .pay ⟨1,[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1],1,1,[]⟩
]
noncomputable def out0 : List Frame := []
theorem check0 : run base page0 [initial] = some out0 := by decide +kernel

noncomputable def pages : List (List Op) := [page0]
theorem certified : Certified base pages :=
  ⟨by decide +kernel, .more check0 (.nil)⟩
end Heavy.AllLow.R_1159
namespace Heavy.AllLow.R_1160
set_option maxHeartbeats 6000000
set_option maxRecDepth 16384
noncomputable def base : List Nat := [32782,32880,35200,45568,52224,61440]

noncomputable def page0 : List Op := [
  .bundle [6162,6164,6168,6178,6210,10258,6180,6184,6212,6216,10260,10264,10274,10306,10276,10280,10308,10312] 6162 ⟨137,[0,24,24,24,24,24,24,18,18,18,18,36,41,41,41,65],12,107,[]⟩,
  .pay ⟨1,[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1],1,1,[]⟩
]
noncomputable def out0 : List Frame := []
theorem check0 : run base page0 [initial] = some out0 := by decide +kernel

noncomputable def pages : List (List Op) := [page0]
theorem certified : Certified base pages :=
  ⟨by decide +kernel, .more check0 (.nil)⟩
end Heavy.AllLow.R_1160
namespace Heavy.AllLow.R_1161
set_option maxHeartbeats 6000000
set_option maxRecDepth 16384
noncomputable def base : List Nat := [32782,32880,35456,41728,52224,61440]

noncomputable def page0 : List Op := [
  .enter 16916,
  .enter 36869,
  .pay ⟨1322,[145,222,367,222,353,229,229,184,184,368,199,259,299,338,353,511],5,1193,[]⟩,
  .image [0,1,2,3,4,5,6,8,7,9,12,13,10,11,14,15] [36869],
  .image [0,1,2,3,4,5,6,10,12,14,7,11,8,13,9,15] [33797,36869],
  .image [0,5,4,6,2,1,3,7,8,9,10,11,12,13,14,15] [32901,33029,33797,36869],
  .pay ⟨153,[0,30,30,30,30,30,30,20,20,40,20,40,20,40,40,70],13,130,[]⟩,
  .image [0,2,1,3,4,5,6,7,8,9,10,11,12,13,14,15] [16916],
  .image [0,1,2,3,5,4,6,7,8,9,10,11,12,13,14,15] [16914,16916],
  .image [0,1,2,3,4,5,6,7,10,11,8,9,12,14,13,15] [16914,16916,16930,16932],
  .image [0,1,3,2,4,5,6,7,8,9,10,11,12,13,14,15] [10260,10276,16916,16932],
  .image [0,1,2,3,4,6,5,7,8,9,10,11,12,13,14,15] [10274,10276,10280,16930,16932,16936],
  .pay ⟨1,[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1],1,1,[]⟩
]
noncomputable def out0 : List Frame := []
theorem check0 : run base page0 [initial] = some out0 := by decide +kernel

noncomputable def pages : List (List Op) := [page0]
theorem certified : Certified base pages :=
  ⟨by decide +kernel, .more check0 (.nil)⟩
end Heavy.AllLow.R_1161
namespace Heavy.AllLow.R_1162
set_option maxHeartbeats 6000000
set_option maxRecDepth 16384
noncomputable def base : List Nat := [32782,32880,36352,37248,59392,61440]

noncomputable def page0 : List Op := [
  .bundle [33537,33153,33409,34049,34305,33921,34432] 33537 ⟨1,[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1],1,1,[]⟩,
  .enter 33041,
  .pay ⟨1184,[96,191,191,191,255,159,159,126,222,126,126,321,225,294,294,611],192,992,[]⟩,
  .image [0,1,2,3,5,4,6,7,8,9,10,11,12,13,14,15] [33041],
  .image [0,1,2,3,4,5,6,8,7,9,10,11,12,13,14,15] [33041,33057],
  .image [0,1,2,3,4,5,6,9,10,7,8,12,11,13,14,15] [32913,32929,33041,33057],
  .image [0,4,5,6,1,2,3,7,8,9,10,11,12,13,14,15] [32913,32929,33041,33057,33297,33313,33809,33825],
  .image [0,1,3,2,4,5,6,7,8,9,10,11,12,13,14,15] [32901,33029,33285,33797],
  .image [0,1,2,3,4,6,5,7,8,9,10,11,12,13,14,15] [32929,33057,33313,33825],
  .pay ⟨129,[0,21,21,21,21,21,21,13,13,17,17,29,37,36,36,66],21,108,[]⟩
]
noncomputable def out0 : List Frame := []
theorem check0 : run base page0 [initial] = some out0 := by decide +kernel

noncomputable def pages : List (List Op) := [page0]
theorem certified : Certified base pages :=
  ⟨by decide +kernel, .more check0 (.nil)⟩
end Heavy.AllLow.R_1162
namespace Heavy.AllLow.R_1163
set_option maxHeartbeats 6000000
set_option maxRecDepth 16384
noncomputable def base : List Nat := [32782,32880,37248,43520,52224,61440]

noncomputable def page0 : List Op := [
  .enter 6216,
  .pay ⟨15,[0,2,2,4,2,2,4,2,2,2,2,4,5,3,3,7],2,13,[]⟩,
  .image [0,1,3,2,4,5,6,7,8,9,10,11,12,13,14,15] [6216],
  .image [0,1,2,3,4,6,5,7,8,9,10,11,12,13,14,15] [6212,6216],
  .image [0,2,1,3,4,5,6,7,8,9,10,11,12,13,14,15] [6180,6212],
  .image [0,1,2,3,5,4,6,7,8,9,10,11,12,13,14,15] [6178,6180,6184],
  .pay ⟨1,[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1],1,1,[]⟩
]
noncomputable def out0 : List Frame := []
theorem check0 : run base page0 [initial] = some out0 := by decide +kernel

noncomputable def pages : List (List Op) := [page0]
theorem certified : Certified base pages :=
  ⟨by decide +kernel, .more check0 (.nil)⟩
end Heavy.AllLow.R_1163
namespace Heavy.AllLow.R_1164
set_option maxHeartbeats 6000000
set_option maxRecDepth 16384
noncomputable def base : List Nat := [32782,32880,41344,51712,52224,61440]

noncomputable def page0 : List Op := [
  .pay ⟨33,[0,5,5,5,5,5,5,4,4,4,4,8,4,8,12,18],7,26,[]⟩
]
noncomputable def out0 : List Frame := []
theorem check0 : run base page0 [initial] = some out0 := by decide +kernel

noncomputable def pages : List (List Op) := [page0]
theorem certified : Certified base pages :=
  ⟨by decide +kernel, .more check0 (.nil)⟩
end Heavy.AllLow.R_1164
namespace Heavy.AllLow.R_1165
set_option maxHeartbeats 6000000
set_option maxRecDepth 16384
noncomputable def base : List Nat := [32782,32880,43520,49536,52224,61440]

noncomputable def page0 : List Op := [
  .pay ⟨43,[0,7,7,7,7,7,7,7,7,7,7,8,7,8,15,22],7,36,[]⟩
]
noncomputable def out0 : List Frame := []
theorem check0 : run base page0 [initial] = some out0 := by decide +kernel

noncomputable def pages : List (List Op) := [page0]
theorem certified : Certified base pages :=
  ⟨by decide +kernel, .more check0 (.nil)⟩
end Heavy.AllLow.R_1165
namespace Heavy.AllLow.R_1166
set_option maxHeartbeats 6000000
set_option maxRecDepth 16384
noncomputable def base : List Nat := [32782,32944,41152,49920,52224,61440]

noncomputable def page0 : List Op := [
  .pay ⟨71,[0,11,11,11,9,9,9,18,9,9,9,9,9,18,27,38],15,56,[]⟩
]
noncomputable def out0 : List Frame := []
theorem check0 : run base page0 [initial] = some out0 := by decide +kernel

noncomputable def pages : List (List Op) := [page0]
theorem certified : Certified base pages :=
  ⟨by decide +kernel, .more check0 (.nil)⟩
end Heavy.AllLow.R_1166
namespace Heavy.AllLow.R_1167
set_option maxHeartbeats 6000000
set_option maxRecDepth 16384
noncomputable def base : List Nat := [32782,32976,32992,49920,52224,61440]

noncomputable def page0 : List Op := [
  .pay ⟨71,[0,11,11,11,9,9,18,18,9,9,9,9,9,9,27,38],15,56,[]⟩
]
noncomputable def out0 : List Frame := []
theorem check0 : run base page0 [initial] = some out0 := by decide +kernel

noncomputable def pages : List (List Op) := [page0]
theorem certified : Certified base pages :=
  ⟨by decide +kernel, .more check0 (.nil)⟩
end Heavy.AllLow.R_1167
namespace Heavy.AllLow.R_1168
set_option maxHeartbeats 6000000
set_option maxRecDepth 16384
noncomputable def base : List Nat := [32782,33072,33216,43520,52224,61440]

noncomputable def page0 : List Op := [
  .enter 9476,
  .pay ⟨493,[0,64,127,64,48,48,48,48,159,63,126,126,63,126,126,238],81,412,[]⟩,
  .image [0,2,1,3,4,5,6,7,8,9,10,11,12,13,14,15] [9476],
  .image [0,1,2,3,4,5,6,7,8,9,12,13,10,11,14,15] [9474,9476],
  .image [0,1,3,2,4,5,6,7,8,9,10,11,12,13,14,15] [6404,9476],
  .image [0,1,2,3,4,5,6,7,8,10,9,11,12,14,13,15] [9474,9476,9480],
  .pay ⟨232,[0,31,31,31,27,27,27,27,54,27,27,54,27,54,54,139],66,193,[]⟩
]
noncomputable def out0 : List Frame := []
theorem check0 : run base page0 [initial] = some out0 := by decide +kernel

noncomputable def pages : List (List Op) := [page0]
theorem certified : Certified base pages :=
  ⟨by decide +kernel, .more check0 (.nil)⟩
end Heavy.AllLow.R_1168
namespace Heavy.AllLow.R_1169
set_option maxHeartbeats 6000000
set_option maxRecDepth 16384
noncomputable def base : List Nat := [32782,33072,33216,50688,59392,61440]

noncomputable def page0 : List Op := [
  .pay ⟨71,[0,11,11,11,9,9,9,9,18,9,9,9,9,18,27,38],15,56,[]⟩
]
noncomputable def out0 : List Frame := []
theorem check0 : run base page0 [initial] = some out0 := by decide +kernel

noncomputable def pages : List (List Op) := [page0]
theorem certified : Certified base pages :=
  ⟨by decide +kernel, .more check0 (.nil)⟩
end Heavy.AllLow.R_1169
namespace Heavy.AllLow.R_1170
set_option maxHeartbeats 6000000
set_option maxRecDepth 16384
noncomputable def base : List Nat := [32782,33984,34560,36912,59392,61440]

noncomputable def page0 : List Op := [
  .enter 33297,
  .pay ⟨149,[12,24,24,24,30,18,18,18,18,30,36,18,35,35,35,77],24,125,[]⟩,
  .image [0,1,2,3,4,5,6,7,9,8,10,11,12,13,14,15] [33297],
  .image [0,1,2,3,5,4,6,7,8,9,10,11,12,13,14,15] [33041,33297],
  .image [0,1,2,3,4,5,8,9,6,7,10,11,12,13,14,15] [33041,33057,33297,33313],
  .bundle [33089,32961,33153,33345,33537,33409] 33089 ⟨1,[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1],1,1,[]⟩,
  .pay ⟨157,[0,24,24,24,18,18,18,18,18,18,36,24,43,49,49,85],30,127,[32817]⟩
]
noncomputable def out0 : List Frame := []
theorem check0 : run base page0 [initial] = some out0 := by decide +kernel

noncomputable def pages : List (List Op) := [page0]
theorem certified : Certified base pages :=
  ⟨by decide +kernel, .more check0 (.nil)⟩
end Heavy.AllLow.R_1170
namespace Heavy.AllLow.R_1171
set_option maxHeartbeats 6000000
set_option maxRecDepth 16384
noncomputable def base : List Nat := [32782,33984,36352,41008,51456,61440]

noncomputable def page0 : List Op := [
  .bundle [10370,11266,11268,11272,25602,25604,25608,10306,10372,10376,10308,10312] 10370 ⟨134,[0,24,24,24,19,19,24,24,19,19,43,38,19,38,38,62],10,105,[]⟩,
  .image [0,1,2,3,6,7,4,5,8,12,13,14,9,10,11,15] [10306,10308,10312,10370,10372,10376],
  .enter 9480,
  .pay ⟨14,[2,2,2,4,2,2,2,2,3,2,4,3,2,4,3,6],1,13,[]⟩,
  .image [0,1,3,2,4,5,6,7,8,9,10,11,12,13,14,15] [9480],
  .image [0,2,1,3,4,5,6,7,8,9,10,11,12,13,14,15] [9476],
  .pay ⟨1,[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1],1,1,[]⟩
]
noncomputable def out0 : List Frame := []
theorem check0 : run base page0 [initial] = some out0 := by decide +kernel

noncomputable def pages : List (List Op) := [page0]
theorem certified : Certified base pages :=
  ⟨by decide +kernel, .more check0 (.nil)⟩
end Heavy.AllLow.R_1171
namespace Heavy.AllLow.R_1172
set_option maxHeartbeats 6000000
set_option maxRecDepth 16384
noncomputable def base : List Nat := [32782,35008,41008,49920,52224,61440]

noncomputable def page0 : List Op := [
  .pay ⟨71,[0,11,11,11,9,9,9,9,9,9,9,18,9,18,27,38],15,56,[]⟩
]
noncomputable def out0 : List Frame := []
theorem check0 : run base page0 [initial] = some out0 := by decide +kernel

noncomputable def pages : List (List Op) := [page0]
theorem certified : Certified base pages :=
  ⟨by decide +kernel, .more check0 (.nil)⟩
end Heavy.AllLow.R_1172
namespace Heavy.AllLow.R_1173
set_option maxHeartbeats 6000000
set_option maxRecDepth 16384
noncomputable def base : List Nat := [32782,35584,36912,41152,52224,61440]

noncomputable def page0 : List Op := [
  .bundle [10276,14340,14338,14344,10260,10274,10280,10258,10264] 10276 ⟨68,[0,12,12,12,12,12,9,9,9,9,9,18,23,20,20,32],6,53,[]⟩,
  .image [0,1,2,3,6,7,4,5,8,9,10,11,13,12,14,15] [10258,10260,10264,10274,10276,10280],
  .pay ⟨1,[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1],1,1,[]⟩
]
noncomputable def out0 : List Frame := []
theorem check0 : run base page0 [initial] = some out0 := by decide +kernel

noncomputable def pages : List (List Op) := [page0]
theorem certified : Certified base pages :=
  ⟨by decide +kernel, .more check0 (.nil)⟩
end Heavy.AllLow.R_1173
namespace Heavy.AllLow.R_1174
set_option maxHeartbeats 6000000
set_option maxRecDepth 16384
noncomputable def base : List Nat := [32782,36096,36352,41008,49344,61440]

noncomputable def page0 : List Op := [
  .enter 32805,
  .pay ⟨225,[17,31,48,31,28,45,28,28,28,28,56,56,28,56,56,115],37,188,[]⟩,
  .image [0,2,1,3,4,5,6,7,8,9,10,11,12,13,14,15] [32805],
  .image [0,1,2,3,5,4,6,7,8,9,10,11,12,13,14,15] [32803,32805],
  .image [0,1,2,3,6,7,4,5,8,9,10,11,12,14,13,15] [32787,32789,32803,32805],
  .image [0,1,3,2,4,5,6,7,8,9,10,11,12,13,14,15] [32837,32901],
  .enter 32865,
  .pay ⟨479,[39,77,77,77,57,96,96,57,57,57,114,114,57,114,114,248],78,401,[]⟩,
  .image [0,1,2,3,5,4,6,7,8,9,10,11,12,13,14,15] [32865],
  .image [0,1,2,3,4,5,7,6,8,9,10,11,12,13,14,15] [32849,32865],
  .bundle [18452,26628,25604,26626,26632,25602,25608,17428,18450,18456,18468,17426,17432,17444,18466,18472,17442,17448] 18452 ⟨274,[0,48,48,48,48,48,35,35,39,39,78,78,39,87,74,130],26,217,[]⟩,
  .image [0,1,2,3,6,7,4,5,8,9,10,11,12,14,13,15] [17426,17428,17432,17442,17444,17448,18450,18452,18456,18466,18468,18472],
  .pay ⟨1,[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1],1,1,[]⟩
]
noncomputable def out0 : List Frame := []
theorem check0 : run base page0 [initial] = some out0 := by decide +kernel

noncomputable def pages : List (List Op) := [page0]
theorem certified : Certified base pages :=
  ⟨by decide +kernel, .more check0 (.nil)⟩
end Heavy.AllLow.R_1174
namespace Heavy.AllLow.R_1175
set_option maxHeartbeats 6000000
set_option maxRecDepth 16384
noncomputable def base : List Nat := [32787,32796,33376,33664,52224,61440]

noncomputable def page0 : List Op := [
  .pay ⟨33,[5,5,5,5,10,5,5,5,5,10,5,5,5,5,10,15],3,30,[]⟩
]
noncomputable def out0 : List Frame := []
theorem check0 : run base page0 [initial] = some out0 := by decide +kernel

noncomputable def pages : List (List Op) := [page0]
theorem certified : Certified base pages :=
  ⟨by decide +kernel, .more check0 (.nil)⟩
end Heavy.AllLow.R_1175
namespace Heavy.AllLow.R_1176
set_option maxHeartbeats 6000000
set_option maxRecDepth 16384
noncomputable def base : List Nat := [32796,32992,34560,55296,59392,61440]

noncomputable def page0 : List Op := [
  .pay ⟨82,[0,0,12,12,12,12,12,12,12,12,12,17,17,17,34,46],12,58,[]⟩
]
noncomputable def out0 : List Frame := []
theorem check0 : run base page0 [initial] = some out0 := by decide +kernel

noncomputable def pages : List (List Op) := [page0]
theorem certified : Certified base pages :=
  ⟨by decide +kernel, .more check0 (.nil)⟩
end Heavy.AllLow.R_1176
namespace Heavy.AllLow.R_1177
set_option maxHeartbeats 6000000
set_option maxRecDepth 16384
noncomputable def base : List Nat := [32796,32992,36352,38144,59392,61440]

noncomputable def page0 : List Op := [
  .enter 32899,
  .pay ⟨47,[6,6,8,8,8,6,6,12,6,6,12,6,15,9,9,23],6,41,[]⟩,
  .image [0,1,2,3,4,5,7,6,8,9,10,11,12,13,14,15] [32899],
  .image [0,1,5,6,7,2,3,4,8,9,10,11,12,13,14,15] [32835,32899],
  .image [0,1,3,2,4,5,6,7,8,9,10,11,12,13,14,15] [32779],
  .image [0,1,2,3,4,6,5,7,8,9,10,11,12,13,14,15] [32835],
  .bundle [33795,36867] 33795 ⟨43,[6,6,8,8,8,8,8,8,6,6,12,6,15,9,9,19],0,37,[]⟩,
  .image [0,1,2,3,4,5,6,7,9,8,10,12,11,13,14,15] [36867],
  .enter 6280,
  .pay ⟨38,[0,0,4,13,4,4,4,13,3,3,6,12,12,9,9,17],6,32,[]⟩,
  .image [0,1,3,2,4,5,6,7,8,9,10,11,12,13,14,15] [6280],
  .image [0,1,2,3,4,5,7,6,8,9,10,11,12,13,14,15] [6276,6280],
  .image [0,1,5,6,7,2,3,4,8,9,10,11,12,13,14,15] [6212,6276,6280],
  .image [0,1,3,2,4,5,6,7,8,9,10,11,12,13,14,15] [6184],
  .image [0,1,2,4,3,5,6,7,8,9,10,11,12,13,14,15] [6280],
  .bundle [9360,9264,9296,9348,9352,17552,9252,9256,9284,9288,17456,17488,17540,17544,17444,17448,17476,17480] 9360 ⟨64,[0,0,10,10,10,10,10,10,7,7,14,9,22,17,17,34],13,51,[]⟩,
  .pay ⟨1,[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1],1,1,[]⟩
]
noncomputable def out0 : List Frame := []
theorem check0 : run base page0 [initial] = some out0 := by decide +kernel

noncomputable def pages : List (List Op) := [page0]
theorem certified : Certified base pages :=
  ⟨by decide +kernel, .more check0 (.nil)⟩
end Heavy.AllLow.R_1177
namespace Heavy.AllLow.R_1178
set_option maxHeartbeats 6000000
set_option maxRecDepth 16384
noncomputable def base : List Nat := [32796,32992,36352,45312,52224,61440]

noncomputable def page0 : List Op := [
  .enter 32779,
  .pay ⟨47,[6,6,6,12,6,8,8,8,6,6,9,9,12,12,9,23],6,41,[]⟩,
  .image [0,1,3,2,4,5,6,7,8,9,10,11,12,13,14,15] [32779],
  .image [0,1,5,6,7,2,3,4,8,9,10,11,12,13,14,15] [32775,32779],
  .image [0,1,2,4,3,5,6,7,8,9,10,11,12,13,14,15] [32779],
  .image [0,1,2,3,4,5,7,6,8,9,10,11,12,13,14,15] [32835],
  .bundle [6216,5192,6184,6212,6224,6280,10312,5160,5188,5200,5256,6180,6192,6276,6288,9288,10280,10308,10320,10376,5156,5168,5252,5264,9256,9284,9296,9352,10276,10288,10372,10384,9252,9264,9348,9360] 6216 ⟨46,[0,0,7,7,7,7,7,7,4,4,11,11,11,11,14,25],10,36,[]⟩,
  .pay ⟨1,[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1],1,1,[]⟩
]
noncomputable def out0 : List Frame := []
theorem check0 : run base page0 [initial] = some out0 := by decide +kernel

noncomputable def pages : List (List Op) := [page0]
theorem certified : Certified base pages :=
  ⟨by decide +kernel, .more check0 (.nil)⟩
end Heavy.AllLow.R_1178
namespace Heavy.AllLow.R_1179
set_option maxHeartbeats 6000000
set_option maxRecDepth 16384
noncomputable def base : List Nat := [32796,32992,37632,44032,52224,61440]

noncomputable def page0 : List Op := [
  .pay ⟨89,[0,0,10,10,10,10,10,10,3,3,21,21,24,21,21,59],24,65,[33027,33283]⟩
]
noncomputable def out0 : List Frame := []
theorem check0 : run base page0 [initial] = some out0 := by decide +kernel

noncomputable def pages : List (List Op) := [page0]
theorem certified : Certified base pages :=
  ⟨by decide +kernel, .more check0 (.nil)⟩
end Heavy.AllLow.R_1179
namespace Heavy.AllLow.R_1180
set_option maxHeartbeats 6000000
set_option maxRecDepth 16384
noncomputable def base : List Nat := [32796,32992,38144,43520,52224,61440]

noncomputable def page0 : List Op := [
  .enter 32803,
  .pay ⟨47,[6,6,8,8,8,12,6,6,6,6,6,9,12,15,9,23],6,41,[]⟩,
  .image [0,1,2,3,4,6,5,7,8,9,10,11,12,13,14,15] [32803],
  .image [0,1,5,6,7,2,3,4,8,9,10,11,12,13,14,15] [32835],
  .image [0,1,2,4,3,5,6,7,8,9,10,11,12,13,14,15] [32779],
  .enter 6192,
  .pay ⟨194,[0,0,22,22,64,64,22,22,21,21,42,63,63,42,42,86],24,170,[34819,36867]⟩,
  .image [0,1,2,4,3,5,6,7,8,9,10,11,12,13,14,15] [6192],
  .image [0,1,2,3,4,6,5,7,8,9,10,11,12,13,14,15] [6184,6192],
  .image [0,1,2,3,4,5,6,7,8,9,12,13,10,11,14,15] [6184,6192,6216,6224],
  .image [0,1,5,6,7,2,3,4,8,9,10,11,12,13,14,15] [6184,6192,6224,9256,9264,9296],
  .image [0,1,3,2,4,5,6,7,8,9,10,11,12,13,14,15] [6184,9256],
  .image [0,1,2,4,3,5,6,7,8,9,10,11,12,13,14,15] [6280,9352],
  .pay ⟨1,[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1],1,1,[]⟩
]
noncomputable def out0 : List Frame := []
theorem check0 : run base page0 [initial] = some out0 := by decide +kernel

noncomputable def pages : List (List Op) := [page0]
theorem certified : Certified base pages :=
  ⟨by decide +kernel, .more check0 (.nil)⟩
end Heavy.AllLow.R_1180
namespace Heavy.AllLow.R_1181
set_option maxHeartbeats 6000000
set_option maxRecDepth 16384
noncomputable def base : List Nat := [32796,32992,39168,43520,52224,61440]

noncomputable def page0 : List Op := [
  .pay ⟨21,[0,0,3,3,3,3,3,3,4,4,4,8,4,4,4,12],3,15,[]⟩
]
noncomputable def out0 : List Frame := []
theorem check0 : run base page0 [initial] = some out0 := by decide +kernel

noncomputable def pages : List (List Op) := [page0]
theorem certified : Certified base pages :=
  ⟨by decide +kernel, .more check0 (.nil)⟩
end Heavy.AllLow.R_1181
namespace Heavy.AllLow.R_1182
set_option maxHeartbeats 6000000
set_option maxRecDepth 16384
noncomputable def base : List Nat := [32796,33120,37248,43520,52224,61440]

noncomputable def page0 : List Op := [
  .enter 32835,
  .pay ⟨47,[6,6,8,8,8,6,12,6,12,6,6,9,12,9,9,23],6,41,[]⟩,
  .image [0,1,2,3,4,6,5,7,8,9,10,11,12,13,14,15] [32835],
  .enter 32775,
  .pay ⟨23,[3,3,6,3,3,3,3,3,6,3,3,4,7,5,5,11],3,20,[]⟩,
  .image [0,1,3,2,4,5,6,7,8,9,10,11,12,13,14,15] [32775],
  .image [0,1,2,4,3,5,6,7,8,9,10,11,12,13,14,15] [32779],
  .enter 33283,
  .pay ⟨62,[9,9,11,11,11,9,9,9,18,12,9,12,15,9,15,29],6,56,[]⟩,
  .image [0,1,2,3,4,5,6,7,8,10,9,11,12,14,13,15] [33283],
  .pay ⟨209,[0,0,32,32,32,27,27,27,54,27,27,54,54,54,54,113],42,167,[32899]⟩
]
noncomputable def out0 : List Frame := []
theorem check0 : run base page0 [initial] = some out0 := by decide +kernel

noncomputable def pages : List (List Op) := [page0]
theorem certified : Certified base pages :=
  ⟨by decide +kernel, .more check0 (.nil)⟩
end Heavy.AllLow.R_1182
namespace Heavy.AllLow.R_1183
set_option maxHeartbeats 6000000
set_option maxRecDepth 16384
noncomputable def base : List Nat := [32796,33120,41344,51712,52224,61440]

noncomputable def page0 : List Op := [
  .pay ⟨44,[0,0,6,6,6,5,5,3,8,6,6,12,6,9,18,26],12,32,[32803,32835,32899]⟩
]
noncomputable def out0 : List Frame := []
theorem check0 : run base page0 [initial] = some out0 := by decide +kernel

noncomputable def pages : List (List Op) := [page0]
theorem certified : Certified base pages :=
  ⟨by decide +kernel, .more check0 (.nil)⟩
end Heavy.AllLow.R_1183
namespace Heavy.AllLow.R_1184
set_option maxHeartbeats 6000000
set_option maxRecDepth 16384
noncomputable def base : List Nat := [32796,33184,33216,43520,52224,61440]

noncomputable def page0 : List Op := [
  .enter 32775,
  .pay ⟨23,[3,3,6,3,3,3,3,6,6,3,3,5,3,5,5,11],3,20,[]⟩,
  .image [0,1,3,2,4,5,6,7,8,9,10,11,12,13,14,15] [32775],
  .image [0,1,2,4,3,5,6,7,8,9,10,11,12,13,14,15] [32779],
  .enter 33795,
  .pay ⟨57,[8,8,10,10,10,8,8,16,16,8,12,9,8,13,9,27],6,51,[]⟩,
  .image [0,1,2,3,4,5,6,7,8,9,12,13,10,11,14,15] [33795],
  .image [0,1,2,3,4,5,6,7,8,10,9,11,12,14,13,15] [33795],
  .enter 6404,
  .pay ⟨316,[0,0,85,37,37,24,24,48,96,48,48,96,72,72,72,157],63,253,[]⟩,
  .image [0,1,3,2,4,5,6,7,8,9,10,11,12,13,14,15] [6404],
  .image [0,1,2,3,4,5,6,8,7,9,10,11,12,13,14,15] [6404,6408],
  .image [0,1,2,3,4,5,6,7,8,9,12,13,10,11,14,15] [6276,6280,6404,6408],
  .image [0,1,2,4,3,5,6,7,8,9,10,11,12,13,14,15] [6280,6408,9352,9480],
  .image [0,1,2,3,4,5,6,7,8,10,9,11,12,14,13,15] [9348,9352,9360,9476,9480,9488],
  .pay ⟨232,[0,0,31,31,31,27,27,54,54,27,27,54,27,54,54,139],66,193,[32803,32835]⟩
]
noncomputable def out0 : List Frame := []
theorem check0 : run base page0 [initial] = some out0 := by decide +kernel

noncomputable def pages : List (List Op) := [page0]
theorem certified : Certified base pages :=
  ⟨by decide +kernel, .more check0 (.nil)⟩
end Heavy.AllLow.R_1184
namespace Heavy.AllLow.R_1185
set_option maxHeartbeats 6000000
set_option maxRecDepth 16384
noncomputable def base : List Nat := [32796,33184,33216,50688,59392,61440]

noncomputable def page0 : List Op := [
  .pay ⟨22,[0,0,3,3,3,1,3,4,4,3,3,3,3,6,9,13],6,16,[32803]⟩
]
noncomputable def out0 : List Frame := []
theorem check0 : run base page0 [initial] = some out0 := by decide +kernel

noncomputable def pages : List (List Op) := [page0]
theorem certified : Certified base pages :=
  ⟨by decide +kernel, .more check0 (.nil)⟩
end Heavy.AllLow.R_1185
namespace Heavy.AllLow.R_1186
set_option maxHeartbeats 6000000
set_option maxRecDepth 16384
noncomputable def base : List Nat := [32796,33376,33664,39936,59392,61440]

noncomputable def page0 : List Op := [
  .pay ⟨32,[0,0,4,4,4,3,3,3,3,6,8,8,8,8,8,20],6,23,[]⟩
]
noncomputable def out0 : List Frame := []
theorem check0 : run base page0 [initial] = some out0 := by decide +kernel

noncomputable def pages : List (List Op) := [page0]
theorem certified : Certified base pages :=
  ⟨by decide +kernel, .more check0 (.nil)⟩
end Heavy.AllLow.R_1186
namespace Heavy.AllLow.R_1187
set_option maxHeartbeats 6000000
set_option maxRecDepth 16384
noncomputable def base : List Nat := [32796,33440,35584,41152,52224,61440]

noncomputable def page0 : List Op := [
  .enter 32779,
  .pay ⟨108,[13,13,14,27,14,13,13,26,13,26,13,26,13,26,26,53],16,92,[]⟩,
  .image [0,1,3,2,4,5,6,7,8,9,10,11,12,13,14,15] [32779],
  .image [0,1,2,4,3,5,6,7,8,9,10,11,12,13,14,15] [32779],
  .enter 32803,
  .pay ⟨52,[7,7,9,9,9,9,7,9,7,9,7,14,7,14,14,25],6,46,[]⟩,
  .image [0,1,2,3,4,8,10,11,5,9,6,7,12,14,13,15] [32803],
  .image [0,1,2,3,4,6,5,7,12,13,10,14,8,9,11,15] [32803,33027],
  .image [0,1,2,3,4,5,8,9,6,7,12,13,10,11,14,15] [36867],
  .pay ⟨71,[0,0,11,11,11,9,9,18,9,18,9,18,9,18,18,38],15,56,[]⟩
]
noncomputable def out0 : List Frame := []
theorem check0 : run base page0 [initial] = some out0 := by decide +kernel

noncomputable def pages : List (List Op) := [page0]
theorem certified : Certified base pages :=
  ⟨by decide +kernel, .more check0 (.nil)⟩
end Heavy.AllLow.R_1187
namespace Heavy.AllLow.R_1188
set_option maxHeartbeats 6000000
set_option maxRecDepth 16384
noncomputable def base : List Nat := [32796,33888,36352,37248,59392,61440]

noncomputable def page0 : List Op := [
  .enter 32787,
  .pay ⟨23,[3,3,3,3,6,3,3,3,3,3,6,3,8,5,5,11],3,20,[]⟩,
  .image [0,1,2,4,3,5,6,7,8,9,10,11,12,13,14,15] [32787],
  .image [0,1,3,2,4,5,6,7,8,9,10,11,12,13,14,15] [32779],
  .enter 33027,
  .pay ⟨47,[6,6,8,8,8,6,6,6,12,6,12,6,15,9,9,23],6,41,[]⟩,
  .image [0,1,2,3,4,5,6,8,7,9,10,11,12,13,14,15] [33027],
  .enter 32835,
  .pay ⟨47,[6,6,8,8,8,6,12,6,6,6,12,6,15,9,9,23],6,41,[]⟩,
  .image [0,1,2,3,4,6,5,7,8,9,10,11,12,13,14,15] [32835],
  .pay ⟨209,[0,0,32,32,32,27,27,27,27,27,54,54,54,54,54,113],42,167,[33283]⟩
]
noncomputable def out0 : List Frame := []
theorem check0 : run base page0 [initial] = some out0 := by decide +kernel

noncomputable def pages : List (List Op) := [page0]
theorem certified : Certified base pages :=
  ⟨by decide +kernel, .more check0 (.nil)⟩
end Heavy.AllLow.R_1188
namespace Heavy.AllLow.R_1189
set_option maxHeartbeats 6000000
set_option maxRecDepth 16384
noncomputable def base : List Nat := [32796,33888,36352,45184,51456,61440]

noncomputable def page0 : List Op := [
  .enter 32835,
  .pay ⟨47,[6,6,8,8,8,6,12,6,6,6,12,12,9,9,9,23],6,41,[]⟩,
  .image [0,1,2,3,4,6,5,7,8,9,10,11,12,13,14,15] [32835],
  .enter 33027,
  .pay ⟨62,[9,9,11,11,11,9,9,9,12,9,18,12,15,15,9,29],6,56,[]⟩,
  .enter 32899,
  .pay ⟨233,[33,33,41,41,41,33,33,51,33,33,66,66,36,36,51,110],24,209,[]⟩,
  .pay ⟨133,[0,0,18,18,18,12,12,6,12,18,30,30,37,37,43,79],36,97,[]⟩
]
noncomputable def out0 : List Frame := []
theorem check0 : run base page0 [initial] = some out0 := by decide +kernel

noncomputable def pages : List (List Op) := [page0]
theorem certified : Certified base pages :=
  ⟨by decide +kernel, .more check0 (.nil)⟩
end Heavy.AllLow.R_1189
namespace Heavy.AllLow.R_1190
set_option maxHeartbeats 6000000
set_option maxRecDepth 16384
noncomputable def base : List Nat := [32796,34176,36960,43520,52224,61440]

noncomputable def page0 : List Op := [
  .enter 33027,
  .pay ⟨94,[12,12,16,16,16,12,12,12,24,12,15,15,27,27,18,46],12,82,[]⟩,
  .image [0,1,2,3,4,5,6,8,7,9,10,11,12,13,14,15] [33027],
  .image [0,1,2,3,4,7,8,5,6,9,12,13,10,11,14,15] [32899,33027],
  .pay ⟨44,[0,0,6,6,6,3,3,3,3,3,12,9,14,11,17,26],12,32,[33283]⟩
]
noncomputable def out0 : List Frame := []
theorem check0 : run base page0 [initial] = some out0 := by decide +kernel

noncomputable def pages : List (List Op) := [page0]
theorem certified : Certified base pages :=
  ⟨by decide +kernel, .more check0 (.nil)⟩
end Heavy.AllLow.R_1190
namespace Heavy.AllLow.R_1191
set_option maxHeartbeats 6000000
set_option maxRecDepth 16384
noncomputable def base : List Nat := [32796,35200,36960,43520,52224,61440]

noncomputable def page0 : List Op := [
  .pay ⟨44,[0,0,6,6,6,5,5,6,6,6,6,18,8,9,9,26],12,32,[32803,32835]⟩
]
noncomputable def out0 : List Frame := []
theorem check0 : run base page0 [initial] = some out0 := by decide +kernel

noncomputable def pages : List (List Op) := [page0]
theorem certified : Certified base pages :=
  ⟨by decide +kernel, .more check0 (.nil)⟩
end Heavy.AllLow.R_1191
namespace Heavy.AllLow.R_1192
set_option maxHeartbeats 6000000
set_option maxRecDepth 16384
noncomputable def base : List Nat := [32796,35456,41056,49920,52224,61440]

noncomputable def page0 : List Op := [
  .pay ⟨66,[0,0,9,9,9,5,5,4,9,13,9,13,12,17,30,39],18,48,[32803,32835,32899]⟩
]
noncomputable def out0 : List Frame := []
theorem check0 : run base page0 [initial] = some out0 := by decide +kernel

noncomputable def pages : List (List Op) := [page0]
theorem certified : Certified base pages :=
  ⟨by decide +kernel, .more check0 (.nil)⟩
end Heavy.AllLow.R_1192
namespace Heavy.AllLow.R_1193
set_option maxHeartbeats 6000000
set_option maxRecDepth 16384
noncomputable def base : List Nat := [32796,35584,41600,49248,52224,61440]

noncomputable def page0 : List Op := [
  .pay ⟨22,[0,0,3,3,3,3,3,1,2,3,3,5,4,5,10,13],6,16,[32899,33027]⟩
]
noncomputable def out0 : List Frame := []
theorem check0 : run base page0 [initial] = some out0 := by decide +kernel

noncomputable def pages : List (List Op) := [page0]
theorem certified : Certified base pages :=
  ⟨by decide +kernel, .more check0 (.nil)⟩
end Heavy.AllLow.R_1193
namespace Heavy.AllLow.R_1194
set_option maxHeartbeats 6000000
set_option maxRecDepth 16384
noncomputable def base : List Nat := [32796,36096,36352,36960,57472,61440]

noncomputable def page0 : List Op := [
  .enter 32899,
  .pay ⟨109,[15,15,19,19,19,15,15,21,15,15,30,30,27,18,18,52],12,97,[]⟩,
  .enter 32803,
  .pay ⟨47,[6,6,8,8,8,12,6,6,6,6,12,12,9,9,9,23],6,41,[]⟩,
  .image [0,1,2,3,4,6,5,7,8,9,10,11,12,13,14,15] [32803],
  .pay ⟨157,[0,0,20,20,20,6,6,6,12,12,24,24,59,59,59,97],48,109,[]⟩
]
noncomputable def out0 : List Frame := []
theorem check0 : run base page0 [initial] = some out0 := by decide +kernel

noncomputable def pages : List (List Op) := [page0]
theorem certified : Certified base pages :=
  ⟨by decide +kernel, .more check0 (.nil)⟩
end Heavy.AllLow.R_1194
namespace Heavy.AllLow.R_1195
set_option maxHeartbeats 6000000
set_option maxRecDepth 16384
noncomputable def base : List Nat := [32796,36352,36960,42112,51456,61440]

noncomputable def page0 : List Op := [
  .enter 32835,
  .pay ⟨47,[6,6,8,8,8,6,12,6,6,6,12,12,9,9,9,23],6,41,[]⟩,
  .image [0,1,2,3,4,6,5,7,8,9,10,11,12,13,14,15] [32835],
  .enter 32899,
  .pay ⟨62,[9,9,11,11,11,9,9,12,9,9,12,18,15,9,15,29],6,56,[]⟩,
  .image [0,1,2,3,4,5,6,8,7,9,11,10,12,14,13,15] [32899],
  .pay ⟨44,[0,0,6,6,6,3,3,3,3,4,7,7,16,16,16,26],12,32,[33283]⟩
]
noncomputable def out0 : List Frame := []
theorem check0 : run base page0 [initial] = some out0 := by decide +kernel

noncomputable def pages : List (List Op) := [page0]
theorem certified : Certified base pages :=
  ⟨by decide +kernel, .more check0 (.nil)⟩
end Heavy.AllLow.R_1195
namespace Heavy.AllLow.R_1196
set_option maxHeartbeats 6000000
set_option maxRecDepth 16384
noncomputable def base : List Nat := [32806,32824,33984,34560,59392,61440]

noncomputable def page0 : List Op := [
  .pay ⟨37,[0,5,5,5,5,10,5,5,5,5,10,5,5,10,10,20],7,30,[]⟩
]
noncomputable def out0 : List Frame := []
theorem check0 : run base page0 [initial] = some out0 := by decide +kernel

noncomputable def pages : List (List Op) := [page0]
theorem certified : Certified base pages :=
  ⟨by decide +kernel, .more check0 (.nil)⟩
end Heavy.AllLow.R_1196
namespace Heavy.AllLow.R_1197
set_option maxHeartbeats 6000000
set_option maxRecDepth 16384
noncomputable def base : List Nat := [32824,33216,36352,38400,59392,61440]

noncomputable def page0 : List Op := [
  .enter 6216,
  .pay ⟨62,[0,0,0,25,4,4,25,4,4,6,6,21,21,15,15,29],12,50,[]⟩,
  .image [0,1,2,4,3,5,6,7,8,9,10,11,12,13,14,15] [6216],
  .image [0,1,2,3,4,5,7,6,8,9,10,11,12,13,14,15] [6216,6224],
  .image [0,1,2,3,5,4,6,7,8,9,10,11,12,13,14,15] [6224,6288],
  .image [0,1,2,3,4,5,6,8,7,9,10,11,12,13,14,15] [6280,6288,6304],
  .bundle [17568,9376,17056,17504,17544,17552,17696,8864,9312,9352,9360,9504,16992,17032,17040,17184,17480,17488,17672,17680,8800,8840,8848,8992,9288,9296,9480,9488,16968,16976,17160,17168,8776,8784,8968,8976] 17568 ⟨22,[0,0,0,3,3,3,3,3,3,3,3,3,7,7,7,13],6,16,[]⟩,
  .pay ⟨1,[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1],1,1,[]⟩
]
noncomputable def out0 : List Frame := []
theorem check0 : run base page0 [initial] = some out0 := by decide +kernel

noncomputable def pages : List (List Op) := [page0]
theorem certified : Certified base pages :=
  ⟨by decide +kernel, .more check0 (.nil)⟩
end Heavy.AllLow.R_1197
