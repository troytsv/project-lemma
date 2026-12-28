module

public import Lemma040.Route

@[expose] public section

namespace Heavy.AllLow.R_1067
set_option maxHeartbeats 6000000
set_option maxRecDepth 16384
noncomputable def base : List Nat := [17504,32880,34432,34560,59392,61440]

noncomputable def page0 : List Op := [
  .pay ⟨39,[0,0,0,0,10,10,10,0,10,10,10,0,10,10,10,20],9,30,[]⟩
]
noncomputable def out0 : List Frame := []
theorem check0 : run base page0 [initial] = some out0 := by decide +kernel

noncomputable def pages : List (List Op) := [page0]
theorem certified : Certified base pages :=
  ⟨by decide +kernel, .more check0 (.nil)⟩
end Heavy.AllLow.R_1067
namespace Heavy.AllLow.R_1068
set_option maxHeartbeats 6000000
set_option maxRecDepth 16384
noncomputable def base : List Nat := [17552,33888,36352,45184,51456,61440]

noncomputable def page0 : List Op := [
  .pay ⟨166,[0,0,0,0,47,12,12,47,12,6,65,18,47,47,59,77],42,124,[]⟩
]
noncomputable def out0 : List Frame := []
theorem check0 : run base page0 [initial] = some out0 := by decide +kernel

noncomputable def pages : List (List Op) := [page0]
theorem certified : Certified base pages :=
  ⟨by decide +kernel, .more check0 (.nil)⟩
end Heavy.AllLow.R_1068
namespace Heavy.AllLow.R_1069
set_option maxHeartbeats 6000000
set_option maxRecDepth 16384
noncomputable def base : List Nat := [17600,18176,33440,39936,59392,61440]

noncomputable def page0 : List Op := [
  .pay ⟨73,[0,0,0,0,0,12,9,12,9,12,26,17,17,17,26,37],18,55,[]⟩
]
noncomputable def out0 : List Frame := []
theorem check0 : run base page0 [initial] = some out0 := by decide +kernel

noncomputable def pages : List (List Op) := [page0]
theorem certified : Certified base pages :=
  ⟨by decide +kernel, .more check0 (.nil)⟩
end Heavy.AllLow.R_1069
namespace Heavy.AllLow.R_1070
set_option maxHeartbeats 6000000
set_option maxRecDepth 16384
noncomputable def base : List Nat := [17600,21760,33840,36352,59392,61440]

noncomputable def page0 : List Op := [
  .enter 6304,
  .pay ⟨54,[0,0,0,0,4,17,4,17,4,4,12,17,17,13,21,21],12,42,[]⟩,
  .image [0,1,2,3,4,5,7,6,8,9,10,11,12,13,14,15] [6304],
  .image [0,1,2,3,5,4,6,7,8,9,10,11,12,13,14,15] [6240,6304],
  .enter 33096,
  .pay ⟨281,[0,0,0,45,37,37,59,30,45,8,75,66,45,87,117,132],74,207,[]⟩,
  .image [0,1,2,3,4,5,7,6,8,9,10,11,12,13,14,15] [33096],
  .image [0,1,3,2,4,5,6,7,8,9,10,11,12,13,14,15] [33096,33160],
  .image [0,1,2,3,6,7,4,5,9,8,10,12,11,13,15,14] [33092,33096,33156,33160],
  .image [0,2,1,3,4,5,6,7,8,9,10,11,12,13,14,15] [16916,16932,33092,33156],
  .image [1,0,2,3,4,5,6,7,8,9,10,11,12,13,14,15] [16914,16930,33090,33154],
  .enter 9225,
  .pay ⟨26,[3,0,0,3,3,3,3,3,3,3,9,3,8,8,11,11],6,20,[9222]⟩,
  .image [1,0,2,3,4,5,6,7,8,9,10,11,12,13,14,15] [9225],
  .image [0,1,3,2,4,5,6,7,8,9,10,11,12,13,14,15] [9225,9226],
  .image [0,2,1,3,4,5,6,7,8,9,10,11,12,13,14,15] [9221,9226],
  .pay ⟨11,[0,0,0,0,1,1,1,1,1,1,4,2,3,3,5,5],4,8,[]⟩
]
noncomputable def out0 : List Frame := []
theorem check0 : run base page0 [initial] = some out0 := by decide +kernel

noncomputable def pages : List (List Op) := [page0]
theorem certified : Certified base pages :=
  ⟨by decide +kernel, .more check0 (.nil)⟩
end Heavy.AllLow.R_1070
namespace Heavy.AllLow.R_1071
set_option maxHeartbeats 6000000
set_option maxRecDepth 16384
noncomputable def base : List Nat := [17600,32944,36352,38144,59392,61440]

noncomputable def page0 : List Op := [
  .enter 6276,
  .pay ⟨218,[0,0,39,0,24,24,32,71,18,18,44,57,57,63,71,99],48,170,[]⟩,
  .image [0,2,1,3,4,5,6,7,8,9,10,11,12,13,14,15] [6276],
  .image [1,0,2,3,4,5,6,7,8,9,10,11,12,13,14,15] [6274],
  .image [0,1,3,2,4,5,6,7,8,9,10,11,12,13,14,15] [6276],
  .enter 6240,
  .pay ⟨268,[0,0,0,0,14,65,65,58,18,18,50,69,69,81,95,131],72,196,[]⟩,
  .image [0,1,2,3,5,4,6,7,8,9,10,11,12,13,14,15] [6240],
  .enter 9240,
  .enter 33795,
  .pay ⟨131,[12,12,0,18,30,12,18,30,12,18,48,18,29,35,35,59],24,95,[]⟩,
  .image [0,2,1,3,4,5,6,7,8,9,10,11,12,13,14,15] [33795],
  .image [1,0,2,3,4,5,6,7,8,9,10,11,12,13,14,15] [33797],
  .enter 17168,
  .pay ⟨152,[0,0,0,0,38,11,27,38,27,27,54,27,27,27,54,65],33,119,[]⟩,
  .enter 9250,
  .pay ⟨22,[0,3,0,3,4,4,6,7,3,3,9,3,3,6,6,7],3,19,[]⟩,
  .image [1,0,2,3,4,5,6,7,8,9,10,11,12,13,14,15] [9250],
  .image [0,2,1,3,4,5,6,7,8,9,10,11,12,13,14,15] [9250],
  .enter 9088,
  .pay ⟨282,[0,0,0,33,55,22,17,87,48,48,113,48,48,81,65,118],66,216,[]⟩,
  .enter 32844,
  .pay ⟨122,[0,0,18,27,27,18,27,27,15,15,39,18,32,29,29,50],18,104,[]⟩,
  .image [0,2,1,3,4,5,6,7,8,9,10,11,12,13,14,15] [32844],
  .image [1,0,2,3,4,5,6,7,8,9,10,11,12,13,14,15] [32842],
  .enter 17441,
  .pay ⟨1418,[171,0,0,228,323,266,171,266,108,192,471,192,276,396,510,563],285,1133,[]⟩,
  .image [1,0,2,3,4,5,6,7,8,9,10,11,12,13,14,15] [17441],
  .image [0,2,1,3,4,5,6,7,8,9,10,11,12,13,14,15] [17442],
  .pay ⟨568,[0,0,0,78,130,52,78,130,51,51,180,102,102,180,180,256],156,463,[7200]⟩,
  .image [0,1,2,3,5,4,6,7,8,9,10,11,12,13,14,15] [9240],
  .image [0,1,3,2,4,5,6,7,8,9,10,11,12,13,14,15] [9240,9256],
  .image [0,2,1,3,4,5,6,7,8,9,10,11,12,13,14,15] [9236,9252],
  .image [1,0,2,3,4,5,6,7,8,9,10,11,12,13,14,15] [9234,9250],
  .bundle [9264,9744,9760] 9264 ⟨44,[0,0,0,0,9,9,9,9,8,10,18,10,8,9,9,18],8,36,[]⟩,
  .image [0,1,2,3,4,5,6,7,9,8,10,12,11,13,14,15] [9744,9760],
  .enter 17168,
  .pay ⟨152,[0,0,0,0,38,11,27,38,27,27,54,27,27,27,54,65],33,119,[]⟩,
  .image [0,1,2,3,5,4,6,7,8,9,10,11,12,13,14,15] [17168],
  .enter 32838,
  .enter 32905,
  .pay ⟨456,[62,62,62,62,77,77,124,139,62,69,131,93,100,124,124,163],0,411,[]⟩,
  .enter 33801,
  .pay ⟨60,[9,9,9,9,11,11,12,14,9,9,21,13,15,10,13,24],0,54,[]⟩,
  .enter 32841,
  .pay ⟨161,[22,22,22,22,27,27,44,49,22,24,46,33,35,44,44,58],0,146,[]⟩,
  .enter 33096,
  .pay ⟨926,[0,132,132,105,186,186,263,212,159,132,212,183,216,213,239,399],78,743,[]⟩,
  .image [3,1,2,0,4,5,6,7,8,9,10,11,12,13,14,15] [33096],
  .image [0,1,2,3,4,5,6,7,9,8,10,12,11,13,14,15] [33089,33096],
  .pay ⟨839,[0,102,102,0,123,123,164,185,81,81,224,126,240,204,266,408],186,674,[]⟩,
  .image [1,0,2,3,4,5,6,7,8,9,10,11,12,13,14,15] [32838],
  .image [0,1,3,2,4,5,6,7,8,9,10,11,12,13,14,15] [32837,32838],
  .image [0,2,1,3,4,5,6,7,8,9,10,11,12,13,14,15] [32837,32842],
  .enter 9088,
  .pay ⟨119,[0,0,0,0,11,11,3,38,24,24,51,24,24,24,27,59],33,86,[]⟩,
  .enter 32902,
  .enter 33096,
  .pay ⟨30,[0,4,4,5,4,4,6,9,6,4,6,7,6,8,9,13],3,23,[]⟩,
  .image [3,1,2,0,4,5,6,7,8,9,10,11,12,13,14,15] [33096],
  .image [0,1,2,3,4,5,6,7,9,8,10,12,11,13,14,15] [33089,33096],
  .pay ⟨423,[0,22,22,0,45,45,45,112,23,23,91,88,88,130,175,221],135,311,[]⟩,
  .image [1,0,2,3,4,5,6,7,8,9,10,11,12,13,14,15] [32902],
  .image [0,1,3,2,4,5,6,7,8,9,10,11,12,13,14,15] [32901,32902],
  .image [0,2,1,3,4,5,6,7,8,9,10,11,12,13,14,15] [32901]
]
noncomputable def out0 : List Frame := [⟨[],[],[9088,32835,32844,32841,32842,32837,32838,17184,17168,9488,9504,9264,9744,9760,9233,9249,9234,9250,9236,9252,9256,9240,6224,6240,6280,6273,6274,6276],[32899,32905,32906,32901,32902]⟩]
theorem check0 : run base page0 [initial] = some out0 := by decide +kernel

noncomputable def page1 : List Op := [
  .enter 6528,
  .pay ⟨10,[0,0,0,0,1,1,1,4,3,1,2,3,3,2,3,4],2,8,[]⟩,
  .image [0,1,2,3,4,5,6,7,9,8,10,12,11,13,14,15] [6528],
  .enter 33092,
  .pay ⟨331,[0,0,30,0,43,43,63,76,60,33,96,66,60,63,96,169],99,265,[]⟩,
  .image [0,2,1,3,4,5,6,7,8,9,10,11,12,13,14,15] [33092],
  .image [0,1,2,3,4,5,6,7,9,8,10,12,11,13,14,15] [33090,33092],
  .image [1,0,2,3,4,5,6,7,8,9,10,11,12,13,14,15] [33090,33346],
  .image [0,1,3,2,4,5,6,7,8,9,10,11,12,13,14,15] [33092,33348],
  .pay ⟨34,[0,0,0,0,4,4,4,8,1,3,8,7,7,10,14,18],12,26,[]⟩
]
noncomputable def out1 : List Frame := []
theorem check1 : run base page1 out0 = some out1 := by decide +kernel

noncomputable def pages : List (List Op) := [page0,page1]
theorem certified : Certified base pages :=
  ⟨by decide +kernel, .more check0 (.more check1 (.nil))⟩
end Heavy.AllLow.R_1071
namespace Heavy.AllLow.R_1072
set_option maxHeartbeats 6000000
set_option maxRecDepth 16384
noncomputable def base : List Nat := [17600,32992,36352,38144,59392,61440]

noncomputable def page0 : List Op := [
  .pay ⟨4,[0,0,0,0,0,1,1,1,0,1,1,1,1,1,1,2],1,3,[]⟩
]
noncomputable def out0 : List Frame := []
theorem check0 : run base page0 [initial] = some out0 := by decide +kernel

noncomputable def pages : List (List Op) := [page0]
theorem certified : Certified base pages :=
  ⟨by decide +kernel, .more check0 (.nil)⟩
end Heavy.AllLow.R_1072
namespace Heavy.AllLow.R_1073
set_option maxHeartbeats 6000000
set_option maxRecDepth 16384
noncomputable def base : List Nat := [17600,33600,33664,39936,59392,61440]

noncomputable def page0 : List Op := [
  .pay ⟨64,[0,0,0,0,0,0,9,9,9,9,23,14,14,14,23,37],18,46,[]⟩
]
noncomputable def out0 : List Frame := []
theorem check0 : run base page0 [initial] = some out0 := by decide +kernel

noncomputable def pages : List (List Op) := [page0]
theorem certified : Certified base pages :=
  ⟨by decide +kernel, .more check0 (.nil)⟩
end Heavy.AllLow.R_1073
namespace Heavy.AllLow.R_1074
set_option maxHeartbeats 6000000
set_option maxRecDepth 16384
noncomputable def base : List Nat := [17672,26688,35200,36352,49200,61440]

noncomputable def page0 : List Op := [
  .enter 6184,
  .pay ⟨770,[0,0,0,149,51,132,210,78,146,78,146,288,132,261,329,258],153,617,[]⟩,
  .image [0,1,2,3,5,4,6,7,8,9,10,11,12,13,14,15] [6184],
  .enter 8992,
  .pay ⟨216,[0,0,0,36,19,35,18,70,71,35,36,72,35,53,73,89],38,178,[]⟩,
  .image [0,1,2,3,5,4,6,7,8,9,10,11,12,13,14,15] [8992],
  .image [0,1,2,3,4,5,6,9,10,7,8,11,12,13,14,15] [8976,8992],
  .enter 17156,
  .pay ⟨131,[0,0,24,24,11,11,13,24,48,24,24,37,13,26,61,48],22,109,[18435]⟩,
  .image [0,2,1,3,4,5,6,7,8,9,10,11,12,13,14,15] [17156],
  .image [0,1,2,3,4,5,6,9,10,7,8,11,12,13,14,15] [17154,17156],
  .image [1,0,2,3,4,5,6,7,8,9,10,11,12,13,14,15] [17154,17538],
  .enter 9504,
  .pay ⟨447,[0,0,0,69,46,69,39,67,136,67,136,150,67,106,152,180],92,355,[]⟩,
  .image [0,1,2,3,5,4,6,7,8,9,10,11,12,13,14,15] [9504],
  .bundle [7200,7184] 7200 ⟨269,[0,0,0,30,43,43,30,20,50,43,73,93,43,73,116,106],60,209,[]⟩,
  .image [0,1,2,3,4,5,6,9,10,7,8,11,12,13,14,15] [7184,7200],
  .bundle [18437,18435,18438,49157,34828,49155,49158,34826,40972,40970] 18437 ⟨98,[15,15,15,20,15,15,15,15,20,15,20,30,18,33,38,33],0,83,[]⟩,
  .enter 33089,
  .enter 32842,
  .pay ⟨1063,[114,153,0,184,120,120,267,114,259,171,202,285,267,267,418,405],93,874,[32844]⟩,
  .image [0,2,1,3,4,5,6,7,8,9,10,11,12,13,14,15] [32842],
  .pay ⟨269,[44,0,0,33,25,25,66,22,77,44,55,66,46,68,104,115],55,236,[17025]⟩,
  .image [1,0,2,3,4,5,6,7,8,9,10,11,12,13,14,15] [33089],
  .image [0,1,2,3,4,5,6,9,10,7,8,11,12,13,14,15] [33089,33090],
  .image [0,2,1,3,4,5,6,7,8,9,10,11,12,13,14,15] [33090,33858],
  .enter 18465,
  .enter 17026,
  .pay ⟨134,[13,23,0,28,17,30,21,28,28,28,28,39,17,38,55,39],10,111,[]⟩,
  .image [0,2,1,3,4,5,6,7,8,9,10,11,12,13,14,15] [17026],
  .enter 32841,
  .pay ⟨140,[24,0,0,29,24,24,24,24,29,24,29,48,24,24,53,48],15,125,[]⟩,
  .enter 17025,
  .pay ⟨31,[6,0,0,6,2,8,4,6,6,6,6,10,2,6,14,10],5,26,[]⟩,
  .pay ⟨215,[0,0,0,43,28,28,29,29,43,29,43,58,28,57,99,85],58,185,[]⟩,
  .image [0,1,2,3,5,4,6,7,8,9,10,11,12,13,14,15] [18465],
  .image [1,0,2,3,4,5,6,7,8,9,10,11,12,13,14,15] [18449,18465],
  .image [0,2,1,3,4,5,6,7,8,9,10,11,12,13,14,15] [18450,18466],
  .enter 17025,
  .bundle [17026,17028] 17026 ⟨412,[51,51,51,85,66,66,102,102,85,102,85,102,57,108,157,123],0,367,[]⟩,
  .enter 32841,
  .pay ⟨36,[6,0,0,6,4,4,8,7,7,7,7,10,6,8,16,12],4,32,[]⟩,
  .pay ⟨466,[46,0,0,88,46,46,74,83,97,83,97,120,74,148,208,166],92,402,[]⟩,
  .image [1,0,2,3,4,5,6,7,8,9,10,11,12,13,14,15] [17025],
  .image [0,2,1,3,4,5,6,7,8,9,10,11,12,13,14,15] [17026],
  .enter 32841,
  .pay ⟨355,[60,0,0,79,39,39,60,60,79,60,79,120,60,60,118,159],57,298,[]⟩,
  .image [1,0,2,3,4,5,6,7,8,9,10,11,12,13,14,15] [32841],
  .image [0,2,1,3,4,5,6,7,8,9,10,11,12,13,14,15] [32842],
  .pay ⟨215,[0,0,0,43,28,28,29,29,43,29,43,58,28,57,99,85],58,185,[]⟩
]
noncomputable def out0 : List Frame := []
theorem check0 : run base page0 [initial] = some out0 := by decide +kernel

noncomputable def pages : List (List Op) := [page0]
theorem certified : Certified base pages :=
  ⟨by decide +kernel, .more check0 (.nil)⟩
end Heavy.AllLow.R_1074
namespace Heavy.AllLow.R_1075
set_option maxHeartbeats 6000000
set_option maxRecDepth 16384
noncomputable def base : List Nat := [17680,33888,36352,37248,59392,61440]

noncomputable def page0 : List Op := [
  .pay ⟨304,[0,0,0,0,70,24,24,69,70,69,94,69,69,69,70,162],72,232,[]⟩
]
noncomputable def out0 : List Frame := []
theorem check0 : run base page0 [initial] = some out0 := by decide +kernel

noncomputable def pages : List (List Op) := [page0]
theorem certified : Certified base pages :=
  ⟨by decide +kernel, .more check0 (.nil)⟩
end Heavy.AllLow.R_1075
namespace Heavy.AllLow.R_1076
set_option maxHeartbeats 6000000
set_option maxRecDepth 16384
noncomputable def base : List Nat := [17696,26688,35200,36352,36960,61440]

noncomputable def page0 : List Op := [
  .pay ⟨61,[0,0,0,0,0,13,9,9,13,9,13,18,18,18,22,27],12,49,[]⟩
]
noncomputable def out0 : List Frame := []
theorem check0 : run base page0 [initial] = some out0 := by decide +kernel

noncomputable def pages : List (List Op) := [page0]
theorem certified : Certified base pages :=
  ⟨by decide +kernel, .more check0 (.nil)⟩
end Heavy.AllLow.R_1076
namespace Heavy.AllLow.R_1077
set_option maxHeartbeats 6000000
set_option maxRecDepth 16384
noncomputable def base : List Nat := [17728,32880,36352,37248,59392,61440]

noncomputable def page0 : List Op := [
  .pay ⟨13,[0,0,0,0,1,1,4,3,3,3,3,3,3,3,3,7],3,10,[]⟩
]
noncomputable def out0 : List Frame := []
theorem check0 : run base page0 [initial] = some out0 := by decide +kernel

noncomputable def pages : List (List Op) := [page0]
theorem certified : Certified base pages :=
  ⟨by decide +kernel, .more check0 (.nil)⟩
end Heavy.AllLow.R_1077
namespace Heavy.AllLow.R_1078
set_option maxHeartbeats 6000000
set_option maxRecDepth 16384
noncomputable def base : List Nat := [17728,33376,33664,39936,59392,61440]

noncomputable def page0 : List Op := [
  .pay ⟨34,[0,0,0,0,0,3,6,3,6,6,11,8,8,8,11,19],9,25,[]⟩
]
noncomputable def out0 : List Frame := []
theorem check0 : run base page0 [initial] = some out0 := by decide +kernel

noncomputable def pages : List (List Op) := [page0]
theorem certified : Certified base pages :=
  ⟨by decide +kernel, .more check0 (.nil)⟩
end Heavy.AllLow.R_1078
namespace Heavy.AllLow.R_1079
set_option maxHeartbeats 6000000
set_option maxRecDepth 16384
noncomputable def base : List Nat := [17792,32920,33120,38400,59392,61440]

noncomputable def page0 : List Op := [
  .enter 33798,
  .bundle [33029,33797] 33797 ⟨25,[3,3,6,6,6,4,4,6,7,3,6,3,6,6,6,10],0,22,[]⟩,
  .image [0,2,1,3,4,5,6,7,8,9,10,11,12,13,14,15] [33029],
  .image [0,1,2,5,6,3,4,8,7,9,10,11,12,13,14,15] [33027,33029],
  .bundle [35073,34945] 35073 ⟨30,[4,4,4,5,5,5,5,9,9,4,8,4,8,8,8,11],0,27,[]⟩,
  .pay ⟨526,[0,42,42,84,84,84,84,112,112,81,151,42,162,123,151,246],84,439,[]⟩,
  .image [1,0,2,3,4,5,6,7,8,9,10,11,12,13,14,15] [33798],
  .image [0,2,1,3,4,5,6,7,8,9,10,11,12,13,14,15] [33797],
  .enter 9296,
  .enter 16944,
  .pay ⟨58,[0,0,0,8,17,12,12,10,17,12,14,3,12,15,17,23],9,49,[]⟩,
  .image [0,1,2,5,6,3,4,8,7,9,10,11,12,13,14,15] [16944],
  .bundle [9256,17448] 9256 ⟨241,[0,0,0,36,36,36,36,49,49,69,82,12,69,48,61,120],39,202,[]⟩,
  .enter 8864,
  .pay ⟨250,[0,0,0,31,31,57,57,88,57,57,57,12,57,69,69,100],36,214,[]⟩,
  .image [0,1,2,5,6,3,4,8,7,9,10,11,12,13,14,15] [8864],
  .enter 6416,
  .pay ⟨72,[0,0,0,8,17,8,14,16,19,12,14,15,15,21,23,31],12,60,[]⟩,
  .image [0,1,2,5,6,3,4,8,7,9,10,11,12,13,14,15] [6416],
  .pay ⟨41,[0,0,0,5,8,5,8,9,9,9,13,3,12,9,10,19],9,35,[]⟩,
  .image [0,1,2,4,3,5,6,7,8,9,10,11,12,13,14,15] [9296],
  .image [0,1,2,3,4,6,5,7,8,9,10,11,12,13,14,15] [9288,9296],
  .enter 6304,
  .pay ⟨114,[0,0,0,12,12,29,8,37,24,12,16,21,33,33,37,53],24,90,[]⟩,
  .image [0,1,2,3,4,6,5,7,8,9,10,11,12,13,14,15] [6304],
  .image [0,1,2,5,6,3,4,8,7,9,10,11,12,13,14,15] [6304,6336],
  .enter 33029,
  .bundle [32930,35104] 35104 ⟨346,[42,39,42,56,56,81,42,97,86,78,80,45,114,81,83,137],6,301,[33858]⟩,
  .image [0,1,2,3,4,6,5,7,8,9,10,11,12,13,14,15] [32930],
  .enter 32899,
  .pay ⟨112,[24,12,12,18,18,18,18,31,31,21,22,18,30,27,28,45],3,97,[]⟩,
  .image [2,1,0,3,4,5,6,7,8,9,10,11,12,13,14,15] [32899],
  .enter 34946,
  .pay ⟨82,[12,12,12,12,12,12,12,24,24,13,13,12,22,21,21,34],0,71,[]⟩,
  .pay ⟨661,[87,0,87,117,117,87,87,136,193,147,166,87,207,147,166,294],57,547,[]⟩,
  .image [1,0,2,3,4,5,6,7,8,9,10,11,12,13,14,15] [33029],
  .image [0,1,2,5,6,3,4,8,7,9,10,11,12,13,14,15] [33029,33030],
  .image [0,2,1,3,4,5,6,7,8,9,10,11,12,13,14,15] [32901,33029],
  .bundle [16944,16936,16976,16968] 16944 ⟨151,[0,0,0,24,24,24,24,34,34,21,31,0,63,42,52,69],30,121,[]⟩,
  .bundle [8864,8896] 8864 ⟨11,[0,0,0,2,2,2,2,4,2,2,2,0,3,3,3,5],2,9,[]⟩,
  .image [0,1,2,5,6,3,4,8,7,9,10,11,12,13,14,15] [8864,8896],
  .enter 49157,
  .pay ⟨290,[27,0,27,48,48,48,48,62,62,48,62,48,63,63,104,132],42,242,[]⟩,
  .image [1,0,2,3,4,5,6,7,8,9,10,11,12,13,14,15] [49157],
  .image [0,2,1,3,4,5,6,7,8,9,10,11,12,13,14,15] [49157],
  .bundle [35074,34946] 35074 ⟨304,[0,39,0,39,39,39,39,82,82,66,70,39,93,66,70,144],51,253,[]⟩,
  .image [1,0,2,3,4,5,6,7,8,9,10,11,12,13,14,15] [34946,35074],
  .image [0,2,1,3,4,5,6,7,8,9,10,11,12,13,14,15] [34946,35074],
  .enter 35842,
  .pay ⟨113,[0,10,0,17,17,17,17,25,25,17,35,14,33,20,28,54],24,96,[]⟩,
  .image [1,0,2,3,4,5,6,7,8,9,10,11,12,13,14,15] [35842],
  .image [0,2,1,3,4,5,6,7,8,9,10,11,12,13,14,15] [35842],
  .pay ⟨96,[0,0,0,13,13,13,13,22,22,13,22,0,35,22,31,48],26,79,[]⟩
]
noncomputable def out0 : List Frame := []
theorem check0 : run base page0 [initial] = some out0 := by decide +kernel

noncomputable def pages : List (List Op) := [page0]
theorem certified : Certified base pages :=
  ⟨by decide +kernel, .more check0 (.nil)⟩
end Heavy.AllLow.R_1079
namespace Heavy.AllLow.R_1080
set_option maxHeartbeats 6000000
set_option maxRecDepth 16384
noncomputable def base : List Nat := [17792,33120,36352,38400,59392,61440]

noncomputable def page0 : List Op := [
  .enter 9296,
  .pay ⟨22,[0,0,0,0,3,2,5,3,5,3,6,3,5,8,8,10],6,16,[]⟩,
  .image [0,1,2,3,4,6,5,7,8,9,10,11,12,13,14,15] [9296],
  .image [0,1,2,4,3,5,6,7,8,9,10,11,12,13,14,15] [9264,9296],
  .image [0,1,2,3,4,5,6,7,8,13,14,11,12,9,10,15] [9256,9264,9288,9296],
  .image [0,1,3,2,4,5,6,7,8,9,10,11,12,13,14,15] [9256,9288,16936,16968],
  .image [0,2,1,3,4,5,6,7,8,9,10,11,12,13,14,15] [9252,9284,16932,16964],
  .image [1,0,2,3,4,5,6,7,8,9,10,11,12,13,14,15] [9250,9282,16930,16962],
  .enter 8964,
  .enter 6408,
  .pay ⟨12,[0,0,0,3,0,2,2,2,5,2,2,3,3,3,3,5],2,10,[]⟩,
  .image [0,3,2,1,4,5,6,7,8,9,10,11,12,13,14,15] [6408],
  .image [1,0,2,3,4,5,6,7,8,9,10,11,12,13,14,15] [6402],
  .image [0,1,2,4,3,5,6,7,8,9,10,11,12,13,14,15] [6408],
  .enter 32908,
  .pay ⟨44,[0,0,8,8,0,8,8,8,16,9,9,6,6,11,11,20],8,36,[]⟩,
  .image [0,3,2,1,4,5,6,7,8,9,10,11,12,13,14,15] [32908],
  .image [1,0,2,3,4,5,6,7,8,9,10,11,12,13,14,15] [32902],
  .image [0,1,2,4,3,5,6,7,8,9,10,11,12,13,14,15] [32908],
  .enter 6432,
  .pay ⟨136,[0,0,0,0,0,48,0,10,58,15,25,48,48,33,43,48],30,106,[]⟩,
  .image [0,1,2,3,4,6,5,7,8,9,10,11,12,13,14,15] [6432],
  .enter 6404,
  .pay ⟨61,[0,0,12,0,0,5,5,5,22,12,17,12,12,12,17,29],15,46,[]⟩,
  .bundle [17088,8896,16992,17056,8864,9408,9312,9376] 17088 ⟨4,[0,0,0,0,0,1,1,1,1,1,1,0,1,1,1,2],1,3,[]⟩,
  .bundle [8961,8962,8968,8976] 8961 ⟨99,[13,13,13,13,13,15,15,16,31,26,26,18,18,26,26,38],6,85,[6528]⟩,
  .pay ⟨17,[0,0,0,0,0,2,2,2,4,2,4,2,5,5,7,9],6,13,[]⟩,
  .image [0,2,1,3,4,5,6,7,8,9,10,11,12,13,14,15] [8964],
  .image [1,0,2,3,4,5,6,7,8,9,10,11,12,13,14,15] [8962],
  .image [0,1,3,2,4,5,6,7,8,9,10,11,12,13,14,15] [8964],
  .image [0,1,2,4,3,5,6,7,8,9,10,11,12,13,14,15] [8968],
  .enter 6401,
  .pay ⟨12,[3,0,0,0,0,2,2,2,5,2,2,3,3,3,3,5],2,10,[]⟩,
  .image [1,0,2,3,4,5,6,7,8,9,10,11,12,13,14,15] [6401],
  .image [0,2,1,3,4,5,6,7,8,9,10,11,12,13,14,15] [6402],
  .image [0,1,3,2,4,5,6,7,8,9,10,11,12,13,14,15] [6404],
  .image [0,1,2,4,3,5,6,7,8,9,10,11,12,13,14,15] [6408],
  .enter 32908,
  .enter 6336,
  .pay ⟨136,[0,0,0,0,0,2,35,35,34,30,32,33,33,33,35,65],36,100,[]⟩,
  .image [0,1,2,3,4,6,5,7,8,9,10,11,12,13,14,15] [6336],
  .enter 32899,
  .pay ⟨368,[51,51,51,51,0,78,78,110,86,78,86,51,105,78,86,156],24,293,[]⟩,
  .image [0,4,2,3,1,5,6,7,8,9,10,11,12,13,14,15] [32899],
  .image [1,0,2,3,4,5,6,7,8,9,10,11,12,13,14,15] [32913],
  .bundle [8896,8864] 8896 ⟨4,[0,0,0,0,0,1,1,1,1,1,1,0,1,1,1,2],1,3,[]⟩,
  .enter 33027,
  .pay ⟨67,[9,9,12,12,0,9,9,14,20,12,14,12,17,17,19,29],6,52,[]⟩,
  .image [0,4,2,3,1,5,6,7,8,9,10,11,12,13,14,15] [33027],
  .image [1,0,2,3,4,5,6,7,8,9,10,11,12,13,14,15] [33041],
  .pay ⟨253,[0,0,24,24,0,33,33,49,58,48,73,24,72,48,73,129],75,202,[]⟩,
  .image [0,2,1,3,4,5,6,7,8,9,10,11,12,13,14,15] [32908],
  .image [0,1,2,4,3,5,6,7,8,9,10,11,12,13,14,15] [32906,32908],
  .image [1,0,2,3,4,5,6,7,8,9,10,11,12,13,14,15] [32906,32914],
  .image [0,1,3,2,4,5,6,7,8,9,10,11,12,13,14,15] [32905,32906,32916],
  .image [0,2,1,3,4,5,6,7,8,9,10,11,12,13,14,15] [32901],
  .enter 6304,
  .pay ⟨136,[0,0,0,0,0,35,2,35,34,30,32,33,33,33,35,65],36,100,[]⟩,
  .image [0,1,2,3,4,6,5,7,8,9,10,11,12,13,14,15] [6304],
  .bundle [8896,8864] 8896 ⟨4,[0,0,0,0,0,1,1,1,1,1,1,0,1,1,1,2],1,3,[]⟩,
  .pay ⟨25,[0,0,0,0,0,3,3,3,6,3,6,3,7,7,10,13],9,19,[]⟩
]
noncomputable def out0 : List Frame := []
theorem check0 : run base page0 [initial] = some out0 := by decide +kernel

noncomputable def pages : List (List Op) := [page0]
theorem certified : Certified base pages :=
  ⟨by decide +kernel, .more check0 (.nil)⟩
end Heavy.AllLow.R_1080
namespace Heavy.AllLow.R_1081
set_option maxHeartbeats 6000000
set_option maxRecDepth 16384
noncomputable def base : List Nat := [17792,33888,36352,37248,59392,61440]

noncomputable def page0 : List Op := [
  .pay ⟨139,[0,0,0,0,0,11,11,32,32,31,43,31,32,32,32,74],33,106,[]⟩
]
noncomputable def out0 : List Frame := []
theorem check0 : run base page0 [initial] = some out0 := by decide +kernel

noncomputable def pages : List (List Op) := [page0]
theorem certified : Certified base pages :=
  ⟨by decide +kernel, .more check0 (.nil)⟩
end Heavy.AllLow.R_1081
namespace Heavy.AllLow.R_1082
set_option maxHeartbeats 6000000
set_option maxRecDepth 16384
noncomputable def base : List Nat := [17936,33376,33664,39936,59392,61440]

noncomputable def page0 : List Op := [
  .pay ⟨122,[0,0,0,0,12,9,9,9,9,30,40,28,28,28,40,74],36,86,[]⟩
]
noncomputable def out0 : List Frame := []
theorem check0 : run base page0 [initial] = some out0 := by decide +kernel

noncomputable def pages : List (List Op) := [page0]
theorem certified : Certified base pages :=
  ⟨by decide +kernel, .more check0 (.nil)⟩
end Heavy.AllLow.R_1082
namespace Heavy.AllLow.R_1083
set_option maxHeartbeats 6000000
set_option maxRecDepth 16384
noncomputable def base : List Nat := [17952,33600,33664,39936,59392,61440]

noncomputable def page0 : List Op := [
  .pay ⟨148,[0,0,0,0,0,15,9,9,18,33,50,35,35,35,50,88],45,103,[]⟩
]
noncomputable def out0 : List Frame := []
theorem check0 : run base page0 [initial] = some out0 := by decide +kernel

noncomputable def pages : List (List Op) := [page0]
theorem certified : Certified base pages :=
  ⟨by decide +kernel, .more check0 (.nil)⟩
end Heavy.AllLow.R_1083
namespace Heavy.AllLow.R_1084
set_option maxHeartbeats 6000000
set_option maxRecDepth 16384
noncomputable def base : List Nat := [18048,18176,33216,39936,59392,61440]

noncomputable def page0 : List Op := [
  .pay ⟨64,[0,0,0,0,0,0,9,9,9,9,23,14,14,14,23,37],18,46,[]⟩
]
noncomputable def out0 : List Frame := []
theorem check0 : run base page0 [initial] = some out0 := by decide +kernel

noncomputable def pages : List (List Op) := [page0]
theorem certified : Certified base pages :=
  ⟨by decide +kernel, .more check0 (.nil)⟩
end Heavy.AllLow.R_1084
namespace Heavy.AllLow.R_1085
set_option maxHeartbeats 6000000
set_option maxRecDepth 16384
noncomputable def base : List Nat := [18048,18176,33376,39936,59392,61440]

noncomputable def page0 : List Op := [
  .pay ⟨148,[0,0,0,0,0,15,15,9,9,33,53,35,35,35,53,85],45,103,[]⟩
]
noncomputable def out0 : List Frame := []
theorem check0 : run base page0 [initial] = some out0 := by decide +kernel

noncomputable def pages : List (List Op) := [page0]
theorem certified : Certified base pages :=
  ⟨by decide +kernel, .more check0 (.nil)⟩
end Heavy.AllLow.R_1085
namespace Heavy.AllLow.R_1086
set_option maxHeartbeats 6000000
set_option maxRecDepth 16384
noncomputable def base : List Nat := [18048,18752,34560,37056,59392,61440]

noncomputable def page0 : List Op := [
  .pay ⟨86,[0,0,0,0,0,0,16,17,17,18,18,20,28,32,33,33],20,66,[]⟩
]
noncomputable def out0 : List Frame := []
theorem check0 : run base page0 [initial] = some out0 := by decide +kernel

noncomputable def pages : List (List Op) := [page0]
theorem certified : Certified base pages :=
  ⟨by decide +kernel, .more check0 (.nil)⟩
end Heavy.AllLow.R_1086
namespace Heavy.AllLow.R_1087
set_option maxHeartbeats 6000000
set_option maxRecDepth 16384
noncomputable def base : List Nat := [18048,20800,32992,34560,59392,61440]

noncomputable def page0 : List Op := [
  .pay ⟨442,[0,0,0,0,0,88,88,91,87,90,90,0,168,168,171,175],96,346,[]⟩
]
noncomputable def out0 : List Frame := []
theorem check0 : run base page0 [initial] = some out0 := by decide +kernel

noncomputable def pages : List (List Op) := [page0]
theorem certified : Certified base pages :=
  ⟨by decide +kernel, .more check0 (.nil)⟩
end Heavy.AllLow.R_1087
namespace Heavy.AllLow.R_1088
set_option maxHeartbeats 6000000
set_option maxRecDepth 16384
noncomputable def base : List Nat := [18048,26656,35200,36352,49472,61440]

noncomputable def page0 : List Op := [
  .pay ⟨85,[0,0,0,0,0,7,0,25,25,25,25,32,7,14,32,32],21,64,[]⟩
]
noncomputable def out0 : List Frame := []
theorem check0 : run base page0 [initial] = some out0 := by decide +kernel

noncomputable def pages : List (List Op) := [page0]
theorem certified : Certified base pages :=
  ⟨by decide +kernel, .more check0 (.nil)⟩
end Heavy.AllLow.R_1088
namespace Heavy.AllLow.R_1089
set_option maxHeartbeats 6000000
set_option maxRecDepth 16384
noncomputable def base : List Nat := [18048,26880,35200,36352,49248,61440]

noncomputable def page0 : List Op := [
  .pay ⟨33,[0,0,0,0,0,3,3,7,9,7,7,9,7,9,17,10],7,26,[]⟩
]
noncomputable def out0 : List Frame := []
theorem check0 : run base page0 [initial] = some out0 := by decide +kernel

noncomputable def pages : List (List Op) := [page0]
theorem certified : Certified base pages :=
  ⟨by decide +kernel, .more check0 (.nil)⟩
end Heavy.AllLow.R_1089
namespace Heavy.AllLow.R_1090
set_option maxHeartbeats 6000000
set_option maxRecDepth 16384
noncomputable def base : List Nat := [18176,24768,33184,43520,52224,61440]

noncomputable def page0 : List Op := [
  .pay ⟨181,[0,0,0,0,0,28,21,28,52,45,45,45,21,66,66,73],42,139,[]⟩
]
noncomputable def out0 : List Frame := []
theorem check0 : run base page0 [initial] = some out0 := by decide +kernel

noncomputable def pages : List (List Op) := [page0]
theorem certified : Certified base pages :=
  ⟨by decide +kernel, .more check0 (.nil)⟩
end Heavy.AllLow.R_1090
namespace Heavy.AllLow.R_1091
set_option maxHeartbeats 6000000
set_option maxRecDepth 16384
noncomputable def base : List Nat := [18176,30720,35200,36352,49248,61440]

noncomputable def page0 : List Op := [
  .pay ⟨33,[0,0,0,0,0,3,3,7,7,7,7,9,9,9,17,10],7,26,[]⟩
]
noncomputable def out0 : List Frame := []
theorem check0 : run base page0 [initial] = some out0 := by decide +kernel

noncomputable def pages : List (List Op) := [page0]
theorem certified : Certified base pages :=
  ⟨by decide +kernel, .more check0 (.nil)⟩
end Heavy.AllLow.R_1091
namespace Heavy.AllLow.R_1092
set_option maxHeartbeats 6000000
set_option maxRecDepth 16384
noncomputable def base : List Nat := [18176,33072,33472,39936,59392,61440]

noncomputable def page0 : List Op := [
  .pay ⟨76,[0,0,0,0,9,9,9,9,15,15,23,17,17,17,23,43],18,58,[]⟩
]
noncomputable def out0 : List Frame := []
theorem check0 : run base page0 [initial] = some out0 := by decide +kernel

noncomputable def pages : List (List Op) := [page0]
theorem certified : Certified base pages :=
  ⟨by decide +kernel, .more check0 (.nil)⟩
end Heavy.AllLow.R_1092
namespace Heavy.AllLow.R_1093
set_option maxHeartbeats 6000000
set_option maxRecDepth 16384
noncomputable def base : List Nat := [18176,33376,37248,43520,52224,61440]

noncomputable def page0 : List Op := [
  .pay ⟨139,[0,0,0,0,0,11,11,31,32,43,32,32,31,32,32,74],33,106,[]⟩
]
noncomputable def out0 : List Frame := []
theorem check0 : run base page0 [initial] = some out0 := by decide +kernel

noncomputable def pages : List (List Op) := [page0]
theorem certified : Certified base pages :=
  ⟨by decide +kernel, .more check0 (.nil)⟩
end Heavy.AllLow.R_1093
namespace Heavy.AllLow.R_1094
set_option maxHeartbeats 6000000
set_option maxRecDepth 16384
noncomputable def base : List Nat := [18456,25856,35200,36352,49248,61440]

noncomputable def page0 : List Op := [
  .pay ⟨290,[0,0,0,23,23,23,23,57,61,57,61,137,57,61,107,137],69,221,[]⟩
]
noncomputable def out0 : List Frame := []
theorem check0 : run base page0 [initial] = some out0 := by decide +kernel

noncomputable def pages : List (List Op) := [page0]
theorem certified : Certified base pages :=
  ⟨by decide +kernel, .more check0 (.nil)⟩
end Heavy.AllLow.R_1094
namespace Heavy.AllLow.R_1095
set_option maxHeartbeats 6000000
set_option maxRecDepth 16384
noncomputable def base : List Nat := [18480,25344,36096,36352,49344,61440]

noncomputable def page0 : List Op := [
  .pay ⟨81,[0,0,0,0,7,7,7,7,23,23,23,30,0,23,37,30],21,60,[]⟩
]
noncomputable def out0 : List Frame := []
theorem check0 : run base page0 [initial] = some out0 := by decide +kernel

noncomputable def pages : List (List Op) := [page0]
theorem certified : Certified base pages :=
  ⟨by decide +kernel, .more check0 (.nil)⟩
end Heavy.AllLow.R_1095
namespace Heavy.AllLow.R_1096
set_option maxHeartbeats 6000000
set_option maxRecDepth 16384
noncomputable def base : List Nat := [18512,36096,36352,36960,57472,61440]

noncomputable def page0 : List Op := [
  .enter 17448,
  .pay ⟨107,[0,0,0,15,15,15,15,0,6,6,27,27,35,35,50,47],30,77,[]⟩,
  .image [0,1,3,2,4,5,6,7,8,9,10,11,12,13,14,15] [17448],
  .image [0,2,1,3,4,5,6,7,8,9,10,11,12,13,14,15] [17444],
  .image [1,0,2,3,4,5,6,7,8,9,10,11,12,13,14,15] [17442],
  .enter 17568,
  .pay ⟨64,[0,0,0,0,7,16,17,16,5,5,16,17,16,16,23,26],15,49,[]⟩,
  .enter 17184,
  .pay ⟨200,[0,0,0,0,38,39,39,0,38,38,38,76,42,41,79,80],44,156,[]⟩,
  .enter 6280,
  .pay ⟨314,[0,0,0,55,50,40,50,55,22,22,44,109,95,95,105,139],70,244,[]⟩,
  .image [0,1,3,2,4,5,6,7,8,9,10,11,12,13,14,15] [6280],
  .image [0,2,1,3,4,5,6,7,8,9,10,11,12,13,14,15] [6276],
  .image [1,0,2,3,4,5,6,7,8,9,10,11,12,13,14,15] [6274],
  .bundle [32920,34840,34952] 32920 ⟨107,[0,0,0,15,20,15,20,15,6,6,12,32,30,30,35,57],30,77,[]⟩,
  .image [0,1,3,2,4,5,6,7,8,9,10,11,12,13,14,15] [32920,34840,34952],
  .image [0,2,1,3,4,5,6,7,8,9,10,11,12,13,14,15] [32916,34836,34948],
  .image [1,0,2,3,4,5,6,7,8,9,10,11,12,13,14,15] [32914,34834,34946],
  .enter 9024,
  .pay ⟨59,[0,0,0,0,8,8,19,0,11,11,11,19,15,18,15,26],14,45,[]⟩,
  .bundle [34856,35336,35329,35330,35456,35584,40984,49164,40977,40978,41232,41488,42000,49157,49158,49284,49409,49412,49536,49665,49668,49792,49920,21248,21508,34825,34826,34828,35080,10784,33304,33328,33840,34819,34821,34822,35073,35074,35200,6784,7296,17952,33297,33298,33300,33348,33424,33552,33812,33860,9792] 34856 ⟨17,[0,0,0,0,2,0,2,0,0,3,3,5,6,6,8,9],6,11,[]⟩,
  .image [0,1,2,3,4,5,6,7,9,8,10,11,12,13,14,15] [6784,9792,10784,17952,33297,33298,33300,33304,33328,33348,33424],
  .enter 32794,
  .enter 32789,
  .pay ⟨8,[1,1,1,1,2,2,2,1,1,1,2,2,3,2,2,3],0,7,[]⟩,
  .enter 32837,
  .pay ⟨289,[40,50,40,50,54,50,94,40,34,34,68,72,75,65,69,115],12,259,[]⟩,
  .pay ⟨64,[0,9,0,9,13,9,13,9,9,9,18,22,12,12,16,30],12,52,[]⟩,
  .image [1,0,2,3,4,5,6,7,8,9,10,11,12,13,14,15] [32794],
  .image [0,1,3,2,4,5,6,7,8,9,10,11,12,13,14,15] [32793,32794],
  .image [0,2,1,3,4,5,6,7,8,9,10,11,12,13,14,15] [32789,32794],
  .enter 10276,
  .enter 9281,
  .pay ⟨73,[10,0,0,0,10,10,20,0,4,4,18,18,25,25,25,33],20,53,[]⟩,
  .image [1,0,2,3,4,5,6,7,8,9,10,11,12,13,14,15] [9281],
  .image [0,3,2,1,4,5,6,7,8,9,10,11,12,13,14,15] [9282],
  .enter 32824,
  .pay ⟨154,[0,0,0,15,30,30,30,0,12,12,24,39,55,40,55,79],45,109,[]⟩,
  .image [0,3,2,1,4,5,6,7,8,9,10,11,12,13,14,15] [32824],
  .image [1,0,2,3,4,5,6,7,8,9,10,11,12,13,14,15] [32818],
  .enter 9408,
  .pay ⟨94,[3,3,3,3,10,21,28,21,6,15,21,28,21,24,28,39],18,73,[]⟩,
  .enter 6288,
  .pay ⟨854,[0,0,55,0,175,105,120,160,52,52,104,279,210,265,280,419],205,649,[]⟩,
  .enter 32944,
  .pay ⟨35,[0,0,0,0,7,7,7,7,2,2,4,11,7,7,14,18],10,25,[]⟩,
  .enter 32844,
  .pay ⟨36,[0,0,5,5,5,5,10,0,3,3,6,11,10,10,10,16],10,31,[]⟩,
  .image [0,3,2,1,4,5,6,7,8,9,10,11,12,13,14,15] [32844],
  .image [1,0,2,3,4,5,6,7,8,9,10,11,12,13,14,15] [32838],
  .enter 32964,
  .pay ⟨452,[0,0,85,0,15,85,185,85,26,26,52,152,85,85,100,222],130,407,[9296]⟩,
  .enter 17476,
  .pay ⟨19,[0,0,4,0,2,4,5,0,1,3,4,6,4,5,6,8],5,15,[]⟩,
  .enter 9284,
  .pay ⟨106,[0,0,24,0,12,18,27,0,9,9,24,30,25,34,37,43],27,82,[]⟩,
  .pay ⟨169,[0,0,0,0,30,30,30,0,12,12,24,54,55,55,55,79],60,139,[]⟩,
  .image [0,2,1,3,4,5,6,7,8,9,10,11,12,13,14,15] [10276],
  .image [1,0,2,3,4,5,6,7,8,9,10,11,12,13,14,15] [10274],
  .image [0,1,3,2,4,5,6,7,8,9,10,11,12,13,14,15] [10276],
  .enter 9282,
  .pay ⟨73,[0,10,0,0,10,10,20,0,4,4,18,18,25,25,25,33],20,53,[]⟩,
  .image [1,0,2,3,4,5,6,7,8,9,10,11,12,13,14,15] [9282],
  .image [0,2,1,3,4,5,6,7,8,9,10,11,12,13,14,15] [9282],
  .image [0,1,3,2,4,5,6,7,8,9,10,11,12,13,14,15] [9284]
]
noncomputable def out0 : List Frame := [⟨[],[],[10280,10273,10274,10276,32787,32796,32789,32790,32793,32794,6528,9536,10528,17696,33041,33042,33044,33048,33072,33092,33168,34856,35336,35329,35330,35456,35584,40984,49164,40977,40978,41232,41488,42000,49157,49158,49284,49409,49412,49536,49665,49668,49792,49920,21248,21508,34825,34826,34828,35080,10784,33304,33328,33840,34819,34821,34822,35073,35074,35200,6784,7296,17952,33297,33298,33300,33348,33424,33552,33812,33860,9792,9024,32913,34833,34945,32914,34834,34946,32916,34836,34948,32920,34840,34952,6273,6274,6276,6280,17184,17568,17441,17442,17444,17448],[9288,9284,9281,9282]⟩]
theorem check0 : run base page0 [initial] = some out0 := by decide +kernel

noncomputable def page1 : List Op := [
  .enter 9264,
  .pay ⟨4,[0,0,0,0,1,1,1,0,0,1,1,1,1,1,1,2],1,3,[]⟩,
  .enter 5264,
  .pay ⟨157,[0,0,0,0,40,15,25,30,6,6,42,37,45,45,55,72],45,122,[]⟩,
  .pay ⟨128,[0,0,0,0,15,15,30,15,9,9,18,33,35,35,50,68],45,98,[]⟩
]
noncomputable def out1 : List Frame := []
theorem check1 : run base page1 out0 = some out1 := by decide +kernel

noncomputable def pages : List (List Op) := [page0,page1]
theorem certified : Certified base pages :=
  ⟨by decide +kernel, .more check0 (.more check1 (.nil))⟩
end Heavy.AllLow.R_1096
namespace Heavy.AllLow.R_1097
set_option maxHeartbeats 6000000
set_option maxRecDepth 16384
noncomputable def base : List Nat := [18528,21120,25856,35200,36352,61440]

noncomputable def page0 : List Op := [
  .pay ⟨10,[0,0,0,0,0,1,1,2,2,2,2,3,3,3,5,3],2,8,[]⟩
]
noncomputable def out0 : List Frame := []
theorem check0 : run base page0 [initial] = some out0 := by decide +kernel

noncomputable def pages : List (List Op) := [page0]
theorem certified : Certified base pages :=
  ⟨by decide +kernel, .more check0 (.nil)⟩
end Heavy.AllLow.R_1097
namespace Heavy.AllLow.R_1098
set_option maxHeartbeats 6000000
set_option maxRecDepth 16384
noncomputable def base : List Nat := [18528,21248,36096,36352,57472,61440]

noncomputable def page0 : List Op := [
  .pay ⟨79,[0,0,0,0,0,7,7,7,22,22,22,29,22,7,36,29],21,58,[]⟩
]
noncomputable def out0 : List Frame := []
theorem check0 : run base page0 [initial] = some out0 := by decide +kernel

noncomputable def pages : List (List Op) := [page0]
theorem certified : Certified base pages :=
  ⟨by decide +kernel, .more check0 (.nil)⟩
end Heavy.AllLow.R_1098
namespace Heavy.AllLow.R_1099
set_option maxHeartbeats 6000000
set_option maxRecDepth 16384
noncomputable def base : List Nat := [18624,25120,33600,33664,52224,61440]

noncomputable def page0 : List Op := [
  .pay ⟨104,[0,0,0,0,0,7,31,31,31,38,0,31,7,14,45,38],28,76,[]⟩
]
noncomputable def out0 : List Frame := []
theorem check0 : run base page0 [initial] = some out0 := by decide +kernel

noncomputable def pages : List (List Op) := [page0]
theorem certified : Certified base pages :=
  ⟨by decide +kernel, .more check0 (.nil)⟩
end Heavy.AllLow.R_1099
namespace Heavy.AllLow.R_1100
set_option maxHeartbeats 6000000
set_option maxRecDepth 16384
noncomputable def base : List Nat := [18752,24736,33376,33664,52224,61440]

noncomputable def page0 : List Op := [
  .pay ⟨5,[0,0,0,0,0,1,1,1,1,2,1,1,1,1,2,2],1,4,[]⟩
]
noncomputable def out0 : List Frame := []
theorem check0 : run base page0 [initial] = some out0 := by decide +kernel

noncomputable def pages : List (List Op) := [page0]
theorem certified : Certified base pages :=
  ⟨by decide +kernel, .more check0 (.nil)⟩
end Heavy.AllLow.R_1100
namespace Heavy.AllLow.R_1101
set_option maxHeartbeats 6000000
set_option maxRecDepth 16384
noncomputable def base : List Nat := [18752,25104,33376,33664,52224,61440]

noncomputable def page0 : List Op := [
  .pay ⟨374,[0,0,0,0,23,77,82,77,82,177,77,82,23,46,128,177],92,282,[]⟩
]
noncomputable def out0 : List Frame := []
theorem check0 : run base page0 [initial] = some out0 := by decide +kernel

noncomputable def pages : List (List Op) := [page0]
theorem certified : Certified base pages :=
  ⟨by decide +kernel, .more check0 (.nil)⟩
end Heavy.AllLow.R_1101
namespace Heavy.AllLow.R_1102
set_option maxHeartbeats 6000000
set_option maxRecDepth 16384
noncomputable def base : List Nat := [18816,24672,33104,43520,52224,61440]

noncomputable def page0 : List Op := [
  .enter 9474,
  .pay ⟨69,[0,11,0,0,11,7,18,11,22,11,11,22,4,22,22,26],14,55,[]⟩,
  .image [1,0,2,3,4,5,6,7,8,9,10,11,12,13,14,15] [9474],
  .image [0,1,2,3,4,7,8,5,6,9,12,13,10,11,14,15] [9473,9474],
  .image [0,2,1,3,4,5,6,7,8,9,10,11,12,13,14,15] [6210,9474],
  .image [0,1,3,2,4,5,6,7,8,9,10,11,12,13,14,15] [6212,9476],
  .bundle [9360,9600] 9360 ⟨78,[0,0,0,0,19,12,12,19,19,7,19,26,2,21,33,28],19,59,[]⟩,
  .image [0,1,2,3,4,7,8,5,6,9,12,13,10,11,14,15] [9360,9600],
  .enter 16920,
  .pay ⟨161,[0,0,0,27,38,21,32,21,32,27,18,39,30,51,69,59],33,128,[]⟩,
  .image [0,1,3,2,4,5,6,7,8,9,10,11,12,13,14,15] [16920],
  .image [0,2,1,3,4,5,6,7,8,9,10,11,12,13,14,15] [16916],
  .image [1,0,2,3,4,5,6,7,8,9,10,11,12,13,14,15] [16914],
  .enter 32930,
  .pay ⟨116,[0,22,0,0,22,22,22,22,22,7,21,28,23,30,44,51],21,95,[]⟩,
  .image [1,0,2,3,4,5,6,7,8,9,10,11,12,13,14,15] [32930],
  .image [0,2,1,3,4,5,6,7,8,9,10,11,12,13,14,15] [32930],
  .image [0,1,3,2,4,5,6,7,8,9,10,11,12,13,14,15] [32932],
  .bundle [17040,16944,33440] 17040 ⟨139,[0,0,0,0,28,27,28,27,28,27,3,30,24,51,54,55],30,109,[]⟩,
  .enter 17160,
  .pay ⟨171,[0,0,0,22,19,7,26,14,48,22,15,29,44,58,80,78],50,128,[6720]⟩,
  .image [0,1,3,2,4,5,6,7,8,9,10,11,12,13,14,15] [17160],
  .image [0,1,2,3,4,7,8,5,6,9,12,13,10,11,14,15] [17156,17160],
  .image [0,2,1,3,4,5,6,7,8,9,10,11,12,13,14,15] [16964,17156],
  .image [1,0,2,3,4,5,6,7,8,9,10,11,12,13,14,15] [16962,17154],
  .enter 6336,
  .pay ⟨601,[0,0,0,0,100,177,211,117,106,45,39,156,111,222,222,184],123,478,[]⟩,
  .image [0,1,2,3,4,7,8,5,6,9,12,13,10,11,14,15] [6336],
  .pay ⟨333,[0,0,0,0,39,22,61,26,65,39,39,104,51,112,138,168],117,255,[6432,9408]⟩
]
noncomputable def out0 : List Frame := []
theorem check0 : run base page0 [initial] = some out0 := by decide +kernel

noncomputable def pages : List (List Op) := [page0]
theorem certified : Certified base pages :=
  ⟨by decide +kernel, .more check0 (.nil)⟩
end Heavy.AllLow.R_1102
namespace Heavy.AllLow.R_1103
set_option maxHeartbeats 6000000
set_option maxRecDepth 16384
noncomputable def base : List Nat := [18816,32944,37184,43520,52224,61440]

noncomputable def page0 : List Op := [
  .pay ⟨7,[0,0,0,0,1,1,1,1,1,0,2,2,2,1,3,4],2,5,[]⟩
]
noncomputable def out0 : List Frame := []
theorem check0 : run base page0 [initial] = some out0 := by decide +kernel

noncomputable def pages : List (List Op) := [page0]
theorem certified : Certified base pages :=
  ⟨by decide +kernel, .more check0 (.nil)⟩
end Heavy.AllLow.R_1103
namespace Heavy.AllLow.R_1104
set_option maxHeartbeats 6000000
set_option maxRecDepth 16384
noncomputable def base : List Nat := [18816,33440,37184,43520,52224,61440]

noncomputable def page0 : List Op := [
  .pay ⟨4,[0,0,0,0,0,1,1,1,1,1,0,1,1,1,1,2],1,3,[]⟩
]
noncomputable def out0 : List Frame := []
theorem check0 : run base page0 [initial] = some out0 := by decide +kernel

noncomputable def pages : List (List Op) := [page0]
theorem certified : Certified base pages :=
  ⟨by decide +kernel, .more check0 (.nil)⟩
end Heavy.AllLow.R_1104
namespace Heavy.AllLow.R_1105
set_option maxHeartbeats 6000000
set_option maxRecDepth 16384
noncomputable def base : List Nat := [18960,33376,33664,40984,52224,61440]

noncomputable def page0 : List Op := [
  .pay ⟨19,[0,0,0,5,5,2,2,3,3,5,5,5,0,5,5,10],4,15,[]⟩
]
noncomputable def out0 : List Frame := []
theorem check0 : run base page0 [initial] = some out0 := by decide +kernel

noncomputable def pages : List (List Op) := [page0]
theorem certified : Certified base pages :=
  ⟨by decide +kernel, .more check0 (.nil)⟩
end Heavy.AllLow.R_1105
