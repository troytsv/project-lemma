module

public import Lemma040.Route

@[expose] public section

namespace Heavy.AllLow.R_28
set_option maxHeartbeats 6000000
set_option maxRecDepth 16384
noncomputable def base : List Nat := [5280,9536,35200,45568,52224,61440]

noncomputable def page0 : List Op := [
  .pay ⟨167,[0,0,0,0,0,31,31,31,31,12,62,57,43,43,57,69],36,131,[]⟩
]
noncomputable def out0 : List Frame := []
theorem check0 : run base page0 [initial] = some out0 := by decide +kernel

noncomputable def pages : List (List Op) := [page0]
theorem certified : Certified base pages :=
  ⟨by decide +kernel, .more check0 (.nil)⟩
end Heavy.AllLow.R_28
namespace Heavy.AllLow.R_29
set_option maxHeartbeats 6000000
set_option maxRecDepth 16384
noncomputable def base : List Nat := [5280,10432,36352,45312,52224,61440]

noncomputable def page0 : List Op := [
  .enter 6168,
  .pay ⟨22,[2,2,2,4,4,3,3,6,2,2,6,7,7,6,6,8],2,18,[]⟩,
  .image [0,1,3,2,4,5,6,7,8,9,10,11,12,13,14,15] [6168],
  .image [0,1,2,3,4,5,6,7,9,8,12,13,10,11,14,15] [6164,6168],
  .image [0,2,1,3,4,5,6,7,8,9,10,11,12,13,14,15] [6164,9236],
  .image [0,1,2,4,3,5,6,7,8,9,10,11,12,13,14,15] [6162,6164,9234,9236],
  .image [1,0,2,3,4,5,6,7,8,9,10,11,12,13,14,15] [6154,6162,9226,9234],
  .image [0,1,3,2,4,5,6,7,8,9,10,11,12,13,14,15] [6153,6154,9225,9226],
  .image [0,2,1,3,4,5,6,7,8,9,10,11,12,13,14,15] [6149,9221],
  .bundle [32906,32899,32902,32905,32908,32914,32920,32901,32913,32916] 32906 ⟨61,[8,8,8,8,8,9,9,18,8,8,17,17,17,17,16,24],3,50,[]⟩,
  .enter 32872,
  .pay ⟨25,[0,0,0,6,0,6,6,6,0,0,6,6,7,7,7,13],6,19,[]⟩,
  .image [0,1,3,2,4,5,6,7,8,9,10,11,12,13,14,15] [32872],
  .image [0,2,1,3,4,5,6,7,8,9,10,11,12,13,14,15] [32868],
  .image [1,0,2,3,4,5,6,7,8,9,10,11,12,13,14,15] [32866],
  .image [0,1,2,4,3,5,6,7,8,9,10,11,12,13,14,15] [32872],
  .enter 17280,
  .pay ⟨39,[0,0,0,0,0,3,3,14,8,8,11,11,11,11,8,16],9,30,[]⟩,
  .enter 33416,
  .pay ⟨139,[0,0,0,36,0,22,22,44,0,36,36,36,37,37,29,65],30,109,[]⟩,
  .image [0,1,3,2,4,5,6,7,8,9,10,11,12,13,14,15] [33416],
  .image [0,1,2,3,4,5,6,7,9,8,12,13,10,11,14,15] [33412,33416],
  .image [0,2,1,3,4,5,6,7,8,9,10,11,12,13,14,15] [33156],
  .image [1,0,2,3,4,5,6,7,8,9,10,11,12,13,14,15] [33154],
  .image [0,1,2,4,3,5,6,7,8,9,10,11,12,13,14,15] [33160],
  .enter 9730,
  .pay ⟨26,[0,6,0,0,0,3,3,6,0,6,9,6,8,11,8,8],6,20,[]⟩,
  .image [1,0,2,3,4,5,6,7,8,9,10,11,12,13,14,15] [9730],
  .image [0,1,2,3,4,5,6,7,9,8,12,13,10,11,14,15] [9729,9730],
  .image [0,1,2,3,4,6,5,7,8,9,11,10,13,12,14,15] [6401,6402],
  .image [0,2,1,3,4,5,6,7,8,9,10,11,12,13,14,15] [6402,9474],
  .image [0,1,3,2,4,5,6,7,8,9,10,11,12,13,14,15] [6404,9476],
  .image [0,1,2,4,3,5,6,7,8,9,10,11,12,13,14,15] [6408,9480],
  .enter 33120,
  .pay ⟨148,[0,0,0,0,0,25,25,50,25,12,37,37,50,50,25,62],36,112,[]⟩,
  .pay ⟨17,[0,0,0,0,0,2,2,4,0,2,6,6,5,5,5,7],6,13,[]⟩
]
noncomputable def out0 : List Frame := []
theorem check0 : run base page0 [initial] = some out0 := by decide +kernel

noncomputable def pages : List (List Op) := [page0]
theorem certified : Certified base pages :=
  ⟨by decide +kernel, .more check0 (.nil)⟩
end Heavy.AllLow.R_29
namespace Heavy.AllLow.R_30
set_option maxHeartbeats 6000000
set_option maxRecDepth 16384
noncomputable def base : List Nat := [5280,14400,19712,25216,36352,61440]

noncomputable def page0 : List Op := [
  .pay ⟨97,[0,0,0,0,0,11,8,17,25,25,44,33,25,31,31,25],22,75,[]⟩
]
noncomputable def out0 : List Frame := []
theorem check0 : run base page0 [initial] = some out0 := by decide +kernel

noncomputable def pages : List (List Op) := [page0]
theorem certified : Certified base pages :=
  ⟨by decide +kernel, .more check0 (.nil)⟩
end Heavy.AllLow.R_30
namespace Heavy.AllLow.R_31
set_option maxHeartbeats 6000000
set_option maxRecDepth 16384
noncomputable def base : List Nat := [5280,22592,36096,36352,57472,61440]

noncomputable def page0 : List Op := [
  .pay ⟨178,[0,0,0,0,0,50,15,50,9,9,68,33,65,50,65,68],45,133,[]⟩
]
noncomputable def out0 : List Frame := []
theorem check0 : run base page0 [initial] = some out0 := by decide +kernel

noncomputable def pages : List (List Op) := [page0]
theorem certified : Certified base pages :=
  ⟨by decide +kernel, .more check0 (.nil)⟩
end Heavy.AllLow.R_31
namespace Heavy.AllLow.R_32
set_option maxHeartbeats 6000000
set_option maxRecDepth 16384
noncomputable def base : List Nat := [5280,27648,35008,36352,53504,61440]

noncomputable def page0 : List Op := [
  .pay ⟨81,[0,0,0,0,0,7,7,14,0,23,30,30,30,23,23,30],21,60,[]⟩
]
noncomputable def out0 : List Frame := []
theorem check0 : run base page0 [initial] = some out0 := by decide +kernel

noncomputable def pages : List (List Op) := [page0]
theorem certified : Certified base pages :=
  ⟨by decide +kernel, .more check0 (.nil)⟩
end Heavy.AllLow.R_32
namespace Heavy.AllLow.R_33
set_option maxHeartbeats 6000000
set_option maxRecDepth 16384
noncomputable def base : List Nat := [5280,27648,36352,39168,49344,61440]

noncomputable def page0 : List Op := [
  .pay ⟨172,[0,0,0,0,0,21,14,35,21,37,58,58,58,37,51,72],42,130,[]⟩
]
noncomputable def out0 : List Frame := []
theorem check0 : run base page0 [initial] = some out0 := by decide +kernel

noncomputable def pages : List (List Op) := [page0]
theorem certified : Certified base pages :=
  ⟨by decide +kernel, .more check0 (.nil)⟩
end Heavy.AllLow.R_33
namespace Heavy.AllLow.R_34
set_option maxHeartbeats 6000000
set_option maxRecDepth 16384
noncomputable def base : List Nat := [5312,6912,27648,36352,49536,61440]

noncomputable def page0 : List Op := [
  .pay ⟨84,[0,0,0,0,0,0,19,19,19,27,27,27,23,23,23,23],15,69,[]⟩
]
noncomputable def out0 : List Frame := []
theorem check0 : run base page0 [initial] = some out0 := by decide +kernel

noncomputable def pages : List (List Op) := [page0]
theorem certified : Certified base pages :=
  ⟨by decide +kernel, .more check0 (.nil)⟩
end Heavy.AllLow.R_34
namespace Heavy.AllLow.R_35
set_option maxHeartbeats 6000000
set_option maxRecDepth 16384
noncomputable def base : List Nat := [5312,10560,33376,33664,52224,61440]

noncomputable def page0 : List Op := [
  .pay ⟨49,[0,0,0,0,0,10,20,10,10,20,10,10,10,10,10,20],9,40,[]⟩
]
noncomputable def out0 : List Frame := []
theorem check0 : run base page0 [initial] = some out0 := by decide +kernel

noncomputable def pages : List (List Op) := [page0]
theorem certified : Certified base pages :=
  ⟨by decide +kernel, .more check0 (.nil)⟩
end Heavy.AllLow.R_35
namespace Heavy.AllLow.R_36
set_option maxHeartbeats 6000000
set_option maxRecDepth 16384
noncomputable def base : List Nat := [5312,11520,14848,33664,52224,61440]

noncomputable def page0 : List Op := [
  .pay ⟨31,[0,0,0,0,0,0,4,7,6,6,10,9,10,9,9,12],6,25,[]⟩
]
noncomputable def out0 : List Frame := []
theorem check0 : run base page0 [initial] = some out0 := by decide +kernel

noncomputable def pages : List (List Op) := [page0]
theorem certified : Certified base pages :=
  ⟨by decide +kernel, .more check0 (.nil)⟩
end Heavy.AllLow.R_36
namespace Heavy.AllLow.R_37
set_option maxHeartbeats 6000000
set_option maxRecDepth 16384
noncomputable def base : List Nat := [5312,26752,36096,36352,49248,61440]

noncomputable def page0 : List Op := [
  .enter 17428,
  .bundle [17418,22530,22536,22529,17411,17417] 17418 ⟨239,[30,30,30,30,30,57,59,59,30,30,62,60,59,57,87,87],3,206,[]⟩,
  .enter 6192,
  .pay ⟨619,[0,0,0,0,105,105,115,115,27,27,169,159,220,210,210,264],135,484,[]⟩,
  .image [0,1,4,3,2,5,6,7,8,9,10,11,12,13,14,15] [6192],
  .enter 32914,
  .enter 17280,
  .pay ⟨32,[0,3,3,0,6,3,5,11,6,6,11,6,5,3,12,12],6,26,[]⟩,
  .enter 9250,
  .pay ⟨428,[0,85,25,0,110,85,85,105,34,34,153,88,85,105,130,153],60,368,[]⟩,
  .enter 32901,
  .pay ⟨1750,[270,270,270,165,270,300,349,589,207,207,463,561,349,447,582,519],0,1543,[]⟩,
  .image [3,1,2,0,4,5,6,7,8,9,10,11,12,13,14,15] [32901],
  .pay ⟨27,[0,3,3,0,6,3,5,8,2,2,9,7,5,6,9,10],6,23,[]⟩,
  .image [0,1,4,3,2,5,6,7,8,9,10,11,12,13,14,15] [32914],
  .image [1,0,2,3,4,5,6,7,8,9,10,11,12,13,14,15] [32902,32914],
  .image [0,3,2,1,4,5,6,7,8,9,10,11,12,13,14,15] [32902,32914],
  .enter 17928,
  .pay ⟨20,[0,0,1,4,1,2,4,4,1,4,8,5,4,6,7,7],4,16,[]⟩,
  .image [0,3,2,1,4,5,6,7,8,9,10,11,12,13,14,15] [17928],
  .image [0,1,2,3,4,5,6,7,9,8,10,11,12,13,14,15] [17922,17928],
  .image [1,0,2,3,4,5,6,7,8,9,10,11,12,13,14,15] [17666,17922],
  .enter 6224,
  .pay ⟨259,[0,0,25,0,55,25,80,40,17,17,59,74,80,65,90,109],55,204,[]⟩,
  .image [0,1,4,3,2,5,6,7,8,9,10,11,12,13,14,15] [6224],
  .enter 9288,
  .pay ⟨147,[0,0,11,23,11,22,45,23,11,11,56,37,23,38,49,59],31,116,[]⟩,
  .image [0,3,2,1,4,5,6,7,8,9,10,11,12,13,14,15] [9288],
  .image [1,0,2,3,4,5,6,7,8,9,10,11,12,13,14,15] [9282],
  .enter 17432,
  .enter 17216,
  .pay ⟨249,[0,0,13,13,26,19,58,48,39,39,104,78,39,39,84,88],48,201,[]⟩,
  .enter 9250,
  .pay ⟨193,[0,21,21,21,42,42,43,43,21,21,64,45,43,45,66,66],21,151,[]⟩,
  .image [1,0,2,3,4,5,6,7,8,9,10,11,12,13,14,15] [9250],
  .enter 17280,
  .pay ⟨669,[0,0,29,29,58,47,116,183,127,127,254,167,116,87,232,274],154,515,[]⟩,
  .enter 21248,
  .pay ⟨71,[0,0,6,6,12,11,13,15,12,12,26,19,17,10,27,20],12,59,[]⟩,
  .pay ⟨433,[0,0,42,21,63,84,97,97,33,33,142,87,97,105,168,171],102,352,[]⟩,
  .image [0,1,4,3,2,5,6,7,8,9,10,11,12,13,14,15] [17432],
  .image [0,3,2,1,4,5,6,7,8,9,10,11,12,13,14,15] [17420,17432],
  .image [1,0,2,3,4,5,6,7,8,9,10,11,12,13,14,15] [17414,17426],
  .enter 33156,
  .pay ⟨38,[0,0,9,0,6,6,8,11,9,3,11,9,8,6,12,15],6,32,[]⟩,
  .image [0,1,4,3,2,5,6,7,8,9,10,11,12,13,14,15] [33156],
  .image [0,1,2,3,4,5,6,7,9,8,10,11,12,13,14,15] [33156,33168],
  .enter 17216,
  .pay ⟨165,[0,0,0,0,0,3,40,31,32,32,63,58,31,26,61,61],41,124,[]⟩,
  .enter 17280,
  .pay ⟨1546,[0,0,51,0,51,105,250,460,363,363,610,411,226,129,546,645],390,1207,[]⟩,
  .enter 21248,
  .pay ⟨92,[0,0,3,0,3,6,20,14,18,18,35,36,23,9,33,33],24,68,[]⟩,
  .enter 9256,
  .pay ⟨82,[0,0,9,9,9,15,16,16,9,9,34,24,16,21,21,30],18,70,[]⟩,
  .image [0,3,2,1,4,5,6,7,8,9,10,11,12,13,14,15] [9256],
  .image [1,0,2,3,4,5,6,7,8,9,10,11,12,13,14,15] [9250],
  .enter 18176,
  .pay ⟨40,[0,0,0,0,0,5,7,8,8,8,18,11,7,8,13,15],9,31,[]⟩,
  .enter 9504,
  .pay ⟨131,[0,0,13,0,13,33,24,24,33,2,59,35,24,33,46,35],26,105,[]⟩,
  .image [0,1,2,3,4,5,6,7,9,8,10,11,12,13,14,15] [9504],
  .pay ⟨54,[0,0,7,0,7,7,12,12,3,3,18,13,12,14,21,20],15,46,[]⟩
]
noncomputable def out0 : List Frame := [⟨[],[],[],[17428]⟩]
theorem check0 : run base page0 [initial] = some out0 := by decide +kernel

noncomputable def page1 : List Op := [
  .image [0,2,1,3,4,5,6,7,8,9,10,11,12,13,14,15] [17428],
  .image [0,1,2,4,3,5,6,7,8,9,10,11,12,13,14,15] [17426,17428],
  .image [1,0,2,3,4,5,6,7,8,9,10,11,12,13,14,15] [17418,17426],
  .image [0,1,3,2,4,5,6,7,8,9,10,11,12,13,14,15] [17417,17418,17428],
  .image [0,2,1,3,4,5,6,7,8,9,10,11,12,13,14,15] [17413],
  .enter 32914,
  .enter 6192,
  .pay ⟨313,[0,35,0,0,70,70,75,75,24,24,88,83,75,70,105,118],50,263,[]⟩,
  .image [0,4,2,3,1,5,6,7,8,9,10,11,12,13,14,15] [6192],
  .enter 32901,
  .pay ⟨140,[20,20,20,13,20,23,23,40,20,20,40,40,37,37,47,47],0,120,[]⟩,
  .image [0,1,3,2,4,5,6,7,8,9,10,11,12,13,14,15] [32901],
  .image [2,1,0,3,4,5,6,7,8,9,10,11,12,13,14,15] [32905],
  .enter 17280,
  .pay ⟨67,[0,5,0,0,5,5,10,26,16,16,21,16,10,5,26,26],15,57,[10400]⟩,
  .bundle [9264,9250] 9264 ⟨369,[0,80,0,0,80,80,80,90,32,32,119,74,80,90,115,144],55,314,[]⟩,
  .pay ⟨1187,[0,162,0,0,162,117,266,311,117,117,383,357,227,201,318,552],324,980,[]⟩,
  .image [1,0,2,3,4,5,6,7,8,9,10,11,12,13,14,15] [32914],
  .image [0,1,2,4,3,5,6,7,8,9,10,11,12,13,14,15] [32913,32914],
  .image [0,2,1,3,4,5,6,7,8,9,10,11,12,13,14,15] [32906,32914],
  .image [0,1,3,2,4,5,6,7,8,9,10,11,12,13,14,15] [32905,32906,32916],
  .image [0,2,1,3,4,5,6,7,8,9,10,11,12,13,14,15] [32901],
  .enter 9024,
  .pay ⟨28,[0,0,0,0,0,3,7,7,4,4,11,8,7,8,7,11],6,22,[]⟩,
  .enter 6178,
  .pay ⟨619,[0,105,0,0,0,105,115,115,27,27,169,159,220,210,210,264],135,484,[]⟩,
  .image [1,0,2,3,4,5,6,7,8,9,10,11,12,13,14,15] [6178],
  .image [0,2,1,3,4,5,6,7,8,9,10,11,12,13,14,15] [6178],
  .image [0,1,3,2,4,5,6,7,8,9,10,11,12,13,14,15] [6180],
  .image [0,1,2,4,3,5,6,7,8,9,10,11,12,13,14,15] [6184],
  .enter 17216,
  .pay ⟨165,[0,0,0,0,0,3,40,31,32,32,63,58,31,26,61,61],41,124,[]⟩,
  .enter 21248,
  .pay ⟨169,[0,0,0,0,0,10,35,25,37,37,62,67,47,15,62,62],45,124,[]⟩,
  .bundle [17442,19458,21506,7200,22530] 7200 ⟨22,[0,5,0,0,0,5,5,5,1,1,7,7,5,5,10,7],5,17,[]⟩,
  .image [1,0,2,3,4,5,6,7,8,9,10,11,12,13,14,15] [17442,19458,21506,22530],
  .image [0,2,1,3,4,5,6,7,8,9,10,11,12,13,14,15] [17442,19458,21506,22530],
  .image [0,1,3,2,4,5,6,7,8,9,10,11,12,13,14,15] [17444,19460,21508,22532],
  .image [0,1,2,4,3,5,6,7,8,9,10,11,12,13,14,15] [17448,19464,21512],
  .enter 17936,
  .pay ⟨160,[0,0,0,0,41,17,32,32,4,45,68,40,28,45,58,53],34,130,[]⟩,
  .image [0,1,2,4,3,5,6,7,8,9,10,11,12,13,14,15] [17936],
  .image [0,1,2,3,4,5,6,7,9,8,10,11,12,13,14,15] [17928,17936],
  .image [0,1,3,2,4,5,6,7,8,9,10,11,12,13,14,15] [17672,17928],
  .image [0,2,1,3,4,5,6,7,8,9,10,11,12,13,14,15] [17668,17924],
  .image [1,0,2,3,4,5,6,7,8,9,10,11,12,13,14,15] [17666,17922],
  .enter 9250,
  .enter 18176,
  .pay ⟨140,[0,6,0,0,0,23,23,30,32,32,64,35,23,26,49,45],27,113,[]⟩,
  .enter 6688,
  .pay ⟨86,[0,0,0,0,0,22,22,22,5,22,27,27,22,22,22,27],15,71,[]⟩,
  .image [0,1,2,3,4,5,6,7,9,8,10,11,12,13,14,15] [6688],
  .enter 33154,
  .pay ⟨209,[0,47,0,0,0,47,56,47,47,3,78,50,28,66,47,78],37,172,[]⟩,
  .image [0,1,2,3,4,5,6,7,9,8,10,11,12,13,14,15] [33154],
  .bundle [9264,9249,9252,9256] 9264 ⟨67,[7,7,7,7,7,15,15,15,7,7,22,15,15,23,16,23],8,60,[]⟩,
  .enter 32944,
  .pay ⟨428,[0,0,0,0,48,96,83,131,24,24,131,120,83,120,120,168],129,371,[]⟩,
  .image [0,1,2,4,3,5,6,7,8,9,10,11,12,13,14,15] [32944],
  .image [0,1,3,2,4,5,6,7,8,9,10,11,12,13,14,15] [32936],
  .image [2,1,0,3,4,5,6,7,8,9,10,11,12,13,14,15] [32932],
  .enter 32930,
  .pay ⟨59,[0,15,0,0,0,15,15,15,2,2,19,19,15,15,15,19],10,49,[]⟩,
  .enter 6210,
  .pay ⟨77,[0,25,0,0,0,10,30,15,6,6,22,27,25,20,15,22],15,67,[]⟩
]
noncomputable def out1 : List Frame := [⟨[9250],[],[32930,32929,32932,32936,32944,9264,9249,9252,9256,33410,33154,6432,6688,18176,17665,17921,17666,17922,17668,17924,17672,17680,17928,17936,17456,19472,21520,17448,19464,21512,22536,17444,19460,21508,22532,17441,19457,21505,22529,17442,19458,21506,7200,22530,21248,17216,6192,6184,6180,6177,6178,9024,32899,32901,32902,32920,32908,32916,32905,32906,32913,32914,17411,17413,17414,17432,17417,17425,17418,17420,17426,17428],[6210]⟩,⟨[],[],[17665,17921,17666,17922,17668,17924,17672,17680,17928,17936,17456,19472,21520,17448,19464,21512,22536,17444,19460,21508,22532,17441,19457,21505,22529,17442,19458,21506,7200,22530,21248,17216,6192,6184,6180,6177,6178,9024,32899,32901,32902,32920,32908,32916,32905,32906,32913,32914,17411,17413,17414,17432,17417,17425,17418,17420,17426,17428],[9250]⟩]
theorem check1 : run base page1 out0 = some out1 := by decide +kernel

noncomputable def page2 : List Op := [
  .pay ⟨34,[0,0,0,0,0,3,7,7,3,3,13,12,7,9,9,15],12,28,[]⟩,
  .image [1,0,2,3,4,5,6,7,8,9,10,11,12,13,14,15] [9250],
  .image [0,2,1,3,4,5,6,7,8,9,10,11,12,13,14,15] [9250],
  .image [0,1,3,2,4,5,6,7,8,9,10,11,12,13,14,15] [9252],
  .image [0,1,2,4,3,5,6,7,8,9,10,11,12,13,14,15] [9256],
  .enter 32944,
  .pay ⟨113,[0,0,0,0,29,29,19,48,4,4,27,41,19,33,33,41],24,93,[17280]⟩,
  .image [0,1,2,4,3,5,6,7,8,9,10,11,12,13,14,15] [32944],
  .image [0,1,3,2,4,5,6,7,8,9,10,11,12,13,14,15] [32936],
  .image [0,2,1,3,4,5,6,7,8,9,10,11,12,13,14,15] [32932],
  .image [1,0,2,3,4,5,6,7,8,9,10,11,12,13,14,15] [32930],
  .enter 17280,
  .pay ⟨397,[0,0,0,0,0,15,70,121,96,96,151,126,55,30,141,171],105,292,[]⟩,
  .enter 6432,
  .pay ⟨86,[0,0,0,0,0,22,22,22,22,5,27,27,22,22,22,27],15,71,[]⟩,
  .image [0,1,2,3,4,5,6,7,9,8,10,11,12,13,14,15] [6432],
  .enter 33409,
  .pay ⟨24,[7,0,0,0,0,0,6,7,0,7,6,6,6,6,6,12],5,19,[]⟩,
  .image [1,0,2,3,4,5,6,7,8,9,10,11,12,13,14,15] [33409],
  .image [0,1,2,3,4,5,6,7,9,8,10,11,12,13,14,15] [33409,33410],
  .image [0,2,1,3,4,5,6,7,8,9,10,11,12,13,14,15] [33154,33410],
  .image [0,1,3,2,4,5,6,7,8,9,10,11,12,13,14,15] [33156,33412],
  .image [0,1,2,4,3,5,6,7,8,9,10,11,12,13,14,15] [33160,33416],
  .pay ⟨817,[0,0,0,0,0,50,193,146,93,93,332,330,146,147,194,380],291,669,[9504,9760]⟩
]
noncomputable def out2 : List Frame := []
theorem check2 : run base page2 out1 = some out2 := by decide +kernel

noncomputable def pages : List (List Op) := [page0,page1,page2]
theorem certified : Certified base pages :=
  ⟨by decide +kernel, .more check0 (.more check1 (.more check2 (.nil)))⟩
end Heavy.AllLow.R_37
namespace Heavy.AllLow.R_38
set_option maxHeartbeats 6000000
set_option maxRecDepth 16384
noncomputable def base : List Nat := [5392,6688,37056,41728,52224,61440]

noncomputable def page0 : List Op := [
  .pay ⟨54,[0,0,0,0,11,11,5,5,11,11,11,11,22,17,17,22],10,44,[]⟩
]
noncomputable def out0 : List Frame := []
theorem check0 : run base page0 [initial] = some out0 := by decide +kernel

noncomputable def pages : List (List Op) := [page0]
theorem certified : Certified base pages :=
  ⟨by decide +kernel, .more check0 (.nil)⟩
end Heavy.AllLow.R_38
namespace Heavy.AllLow.R_39
set_option maxHeartbeats 6000000
set_option maxRecDepth 16384
noncomputable def base : List Nat := [5392,36352,36960,42112,51456,61440]

noncomputable def page0 : List Op := [
  .enter 9024,
  .pay ⟨78,[0,0,0,0,11,9,13,3,24,13,23,24,20,16,24,36],18,60,[]⟩,
  .image [0,1,2,3,4,6,5,7,8,9,10,11,12,13,14,15] [9024],
  .enter 6274,
  .pay ⟨820,[0,150,0,0,154,81,81,150,154,54,208,204,304,219,219,354],162,658,[]⟩,
  .image [1,0,2,3,4,5,6,7,8,9,10,11,12,13,14,15] [6274],
  .image [0,2,1,3,4,5,6,7,8,9,10,11,12,13,14,15] [6274],
  .image [0,1,3,2,4,5,6,7,8,9,10,11,12,13,14,15] [6276],
  .enter 17480,
  .pay ⟨43,[0,0,0,6,6,0,6,0,6,6,12,6,19,13,19,19],12,31,[]⟩,
  .image [0,1,2,3,4,6,5,7,8,9,10,11,12,13,14,15] [17480],
  .image [0,1,3,2,4,5,6,7,8,9,10,11,12,13,14,15] [17448,17480],
  .image [0,2,1,3,4,5,6,7,8,9,10,11,12,13,14,15] [17444,17476],
  .image [1,0,2,3,4,5,6,7,8,9,10,11,12,13,14,15] [17442,17474],
  .enter 32793,
  .bundle [32790,33798] 32790 ⟨318,[35,35,35,35,70,37,37,35,70,41,76,76,119,82,117,125],18,265,[]⟩,
  .pay ⟨371,[33,0,0,33,65,24,24,24,89,24,80,81,137,105,138,186],96,275,[]⟩,
  .image [1,0,2,3,4,5,6,7,8,9,10,11,12,13,14,15] [32793],
  .image [0,1,3,2,4,5,6,7,8,9,10,11,12,13,14,15] [32793,32794],
  .image [0,2,1,3,4,5,6,7,8,9,10,11,12,13,14,15] [32789,32794],
  .bundle [33033,36873,36867,36869,36874,36876,36870,33027,33029,33034,33036,33030,33802,33804,33798] 33033 ⟨176,[23,23,23,23,26,26,26,23,49,23,49,46,52,46,46,72],9,144,[]⟩,
  .enter 6304,
  .pay ⟨832,[0,0,0,0,157,165,24,141,157,63,220,204,298,258,258,345],189,643,[]⟩,
  .image [0,1,2,3,4,6,5,7,8,9,10,11,12,13,14,15] [6304],
  .enter 32817,
  .pay ⟨74,[9,0,0,0,16,12,3,3,16,6,16,15,26,19,25,37],21,56,[10320]⟩,
  .image [0,1,2,3,4,6,5,7,8,9,10,11,12,13,14,15] [32817],
  .image [1,0,2,3,4,5,6,7,8,9,10,11,12,13,14,15] [32817,32849],
  .image [0,2,1,3,4,5,6,7,8,9,10,11,12,13,14,15] [32818,32850],
  .image [0,1,3,2,4,5,6,7,8,9,10,11,12,13,14,15] [32820,32852],
  .bundle [17504,25632,25664] 17504 ⟨14,[0,0,0,0,2,3,3,0,2,3,5,3,5,3,3,6],3,11,[]⟩,
  .enter 32880,
  .pay ⟨70,[0,0,0,0,20,20,20,3,22,3,26,8,22,8,7,33],17,56,[6288]⟩,
  .enter 32913,
  .pay ⟨201,[45,0,0,0,46,16,16,45,46,1,47,46,62,45,45,107],48,153,[]⟩,
  .image [1,0,2,3,4,5,6,7,8,9,10,11,12,13,14,15] [32913],
  .image [0,2,1,3,4,5,6,7,8,9,10,11,12,13,14,15] [32914],
  .image [0,1,3,2,4,5,6,7,8,9,10,11,12,13,14,15] [32916],
  .enter 17600,
  .pay ⟨236,[0,0,0,0,20,0,63,63,35,15,98,30,83,63,78,93],60,191,[10320,32944]⟩,
  .image [0,1,2,3,4,6,5,7,8,9,10,11,12,13,14,15] [17600],
  .enter 10288,
  .enter 10320,
  .pay ⟨238,[0,0,0,0,61,57,57,23,44,17,44,63,89,57,17,114],63,179,[]⟩,
  .pay ⟨656,[0,0,0,0,77,9,9,39,125,48,164,96,290,243,252,348],231,473,[]⟩,
  .image [0,1,2,3,4,6,5,7,8,9,10,11,12,13,14,15] [10288],
  .pay ⟨160,[0,0,0,0,19,3,3,9,31,12,40,24,70,57,60,84],57,115,[]⟩
]
noncomputable def out0 : List Frame := []
theorem check0 : run base page0 [initial] = some out0 := by decide +kernel

noncomputable def pages : List (List Op) := [page0]
theorem certified : Certified base pages :=
  ⟨by decide +kernel, .more check0 (.nil)⟩
end Heavy.AllLow.R_39
namespace Heavy.AllLow.R_40
set_option maxHeartbeats 6000000
set_option maxRecDepth 16384
noncomputable def base : List Nat := [5408,5696,11008,33664,52224,61440]

noncomputable def page0 : List Op := [
  .pay ⟨53,[0,0,0,0,0,7,7,18,18,18,14,11,14,11,18,18],10,43,[]⟩
]
noncomputable def out0 : List Frame := []
theorem check0 : run base page0 [initial] = some out0 := by decide +kernel

noncomputable def pages : List (List Op) := [page0]
theorem certified : Certified base pages :=
  ⟨by decide +kernel, .more check0 (.nil)⟩
end Heavy.AllLow.R_40
namespace Heavy.AllLow.R_41
set_option maxHeartbeats 6000000
set_option maxRecDepth 16384
noncomputable def base : List Nat := [5408,9792,14464,35584,52224,61440]

noncomputable def page0 : List Op := [
  .pay ⟨82,[0,0,0,0,0,14,14,12,14,14,28,27,26,26,27,27],15,67,[]⟩
]
noncomputable def out0 : List Frame := []
theorem check0 : run base page0 [initial] = some out0 := by decide +kernel

noncomputable def pages : List (List Op) := [page0]
theorem certified : Certified base pages :=
  ⟨by decide +kernel, .more check0 (.nil)⟩
end Heavy.AllLow.R_41
namespace Heavy.AllLow.R_42
set_option maxHeartbeats 6000000
set_option maxRecDepth 16384
noncomputable def base : List Nat := [5408,10560,11776,41344,52224,61440]

noncomputable def page0 : List Op := [
  .pay ⟨48,[0,0,0,0,0,4,3,3,10,13,17,16,17,19,13,16],12,36,[]⟩
]
noncomputable def out0 : List Frame := []
theorem check0 : run base page0 [initial] = some out0 := by decide +kernel

noncomputable def pages : List (List Op) := [page0]
theorem certified : Certified base pages :=
  ⟨by decide +kernel, .more check0 (.nil)⟩
end Heavy.AllLow.R_42
namespace Heavy.AllLow.R_43
set_option maxHeartbeats 6000000
set_option maxRecDepth 16384
noncomputable def base : List Nat := [5408,10784,17216,33664,52224,61440]

noncomputable def page0 : List Op := [
  .pay ⟨48,[0,0,0,0,0,20,7,7,14,14,13,13,13,13,13,13],8,40,[]⟩
]
noncomputable def out0 : List Frame := []
theorem check0 : run base page0 [initial] = some out0 := by decide +kernel

noncomputable def pages : List (List Op) := [page0]
theorem certified : Certified base pages :=
  ⟨by decide +kernel, .more check0 (.nil)⟩
end Heavy.AllLow.R_43
namespace Heavy.AllLow.R_44
set_option maxHeartbeats 6000000
set_option maxRecDepth 16384
noncomputable def base : List Nat := [5408,11328,36352,45184,51456,61440]

noncomputable def page0 : List Op := [
  .enter 32880,
  .pay ⟨377,[0,0,0,0,66,71,66,27,71,66,137,132,98,93,66,159],81,296,[]⟩,
  .image [0,1,2,4,3,5,6,7,8,9,10,11,12,13,14,15] [32880],
  .image [0,1,3,2,4,5,6,7,8,9,10,11,12,13,14,15] [32872],
  .image [0,2,1,3,4,5,6,7,8,9,10,11,12,13,14,15] [32868],
  .image [1,0,2,3,4,5,6,7,8,9,10,11,12,13,14,15] [32866],
  .enter 8968,
  .pay ⟨266,[0,0,0,48,0,41,27,27,89,48,68,96,68,75,69,96],54,212,[]⟩,
  .image [0,1,3,2,4,5,6,7,8,9,10,11,12,13,14,15] [8968],
  .image [0,2,1,3,4,5,6,7,8,9,10,11,12,13,14,15] [8964],
  .image [1,0,2,3,4,5,6,7,8,9,10,11,12,13,14,15] [8962],
  .image [0,1,2,4,3,5,6,7,8,9,10,11,12,13,14,15] [8968],
  .enter 32992,
  .pay ⟨263,[0,0,0,0,0,49,49,49,52,6,98,58,92,92,52,101],64,199,[]⟩,
  .enter 6147,
  .pay ⟨22,[4,4,2,2,2,3,3,2,6,2,6,7,7,6,6,8],2,18,[]⟩,
  .image [0,2,1,3,4,5,6,7,8,9,10,11,12,13,14,15] [6147],
  .image [1,0,2,3,4,5,6,7,8,9,10,11,12,13,14,15] [6149],
  .image [0,1,3,2,4,5,6,7,8,9,10,11,12,13,14,15] [6149,6150],
  .image [0,1,2,4,3,5,6,7,8,9,10,11,12,13,14,15] [6153,6154],
  .image [0,2,1,3,4,5,6,7,8,9,10,11,12,13,14,15] [6154,6162],
  .image [0,1,3,2,4,5,6,7,8,9,10,11,12,13,14,15] [6164],
  .enter 17544,
  .pay ⟨276,[0,0,0,54,0,37,19,54,38,54,110,74,91,73,55,109],57,219,[]⟩,
  .image [0,1,3,2,4,5,6,7,8,9,10,11,12,13,14,15] [17544],
  .image [0,2,1,3,4,5,6,7,8,9,10,11,12,13,14,15] [17540],
  .image [1,0,2,3,4,5,6,7,8,9,10,11,12,13,14,15] [17538],
  .image [0,1,2,4,3,5,6,7,8,9,10,11,12,13,14,15] [17544],
  .enter 6280,
  .pay ⟨145,[0,0,0,30,0,18,12,30,18,12,42,42,67,49,37,49],36,109,[]⟩,
  .image [0,1,3,2,4,5,6,7,8,9,10,11,12,13,14,15] [6280],
  .image [0,2,1,3,4,5,6,7,8,9,10,11,12,13,14,15] [6276],
  .image [1,0,2,3,4,5,6,7,8,9,10,11,12,13,14,15] [6274],
  .image [0,1,2,4,3,5,6,7,8,9,10,11,12,13,14,15] [6280],
  .enter 9088,
  .pay ⟨197,[0,0,0,0,0,29,15,36,65,36,59,72,44,51,57,72],45,152,[]⟩,
  .pay ⟨34,[0,0,0,0,0,4,3,0,7,3,10,9,13,12,12,15],12,25,[]⟩
]
noncomputable def out0 : List Frame := []
theorem check0 : run base page0 [initial] = some out0 := by decide +kernel

noncomputable def pages : List (List Op) := [page0]
theorem certified : Certified base pages :=
  ⟨by decide +kernel, .more check0 (.nil)⟩
end Heavy.AllLow.R_44
namespace Heavy.AllLow.R_45
set_option maxHeartbeats 6000000
set_option maxRecDepth 16384
noncomputable def base : List Nat := [5408,11392,36352,37056,51456,61440]

noncomputable def page0 : List Op := [
  .pay ⟨109,[0,0,0,0,0,10,24,24,10,24,34,27,55,24,24,48],27,82,[]⟩
]
noncomputable def out0 : List Frame := []
theorem check0 : run base page0 [initial] = some out0 := by decide +kernel

noncomputable def pages : List (List Op) := [page0]
theorem certified : Certified base pages :=
  ⟨by decide +kernel, .more check0 (.nil)⟩
end Heavy.AllLow.R_45
namespace Heavy.AllLow.R_46
set_option maxHeartbeats 6000000
set_option maxRecDepth 16384
noncomputable def base : List Nat := [5408,14400,36352,42112,51456,61440]

noncomputable def page0 : List Op := [
  .pay ⟨48,[0,0,0,0,0,4,13,3,17,3,10,16,17,16,13,19],12,36,[]⟩
]
noncomputable def out0 : List Frame := []
theorem check0 : run base page0 [initial] = some out0 := by decide +kernel

noncomputable def pages : List (List Op) := [page0]
theorem certified : Certified base pages :=
  ⟨by decide +kernel, .more check0 (.nil)⟩
end Heavy.AllLow.R_46
namespace Heavy.AllLow.R_47
set_option maxHeartbeats 6000000
set_option maxRecDepth 16384
noncomputable def base : List Nat := [5440,6784,9376,11008,52224,61440]

noncomputable def page0 : List Op := [
  .pay ⟨106,[0,0,0,0,0,16,16,29,29,26,32,42,29,29,29,29],19,87,[]⟩
]
noncomputable def out0 : List Frame := []
theorem check0 : run base page0 [initial] = some out0 := by decide +kernel

noncomputable def pages : List (List Op) := [page0]
theorem certified : Certified base pages :=
  ⟨by decide +kernel, .more check0 (.nil)⟩
end Heavy.AllLow.R_47
namespace Heavy.AllLow.R_48
set_option maxHeartbeats 6000000
set_option maxRecDepth 16384
noncomputable def base : List Nat := [5440,6784,9376,41728,52224,61440]

noncomputable def page0 : List Op := [
  .pay ⟨59,[0,0,0,0,0,4,11,15,11,11,15,11,22,25,21,21],12,47,[]⟩
]
noncomputable def out0 : List Frame := []
theorem check0 : run base page0 [initial] = some out0 := by decide +kernel

noncomputable def pages : List (List Op) := [page0]
theorem certified : Certified base pages :=
  ⟨by decide +kernel, .more check0 (.nil)⟩
end Heavy.AllLow.R_48
namespace Heavy.AllLow.R_49
set_option maxHeartbeats 6000000
set_option maxRecDepth 16384
noncomputable def base : List Nat := [5440,6784,11008,33184,52224,61440]

noncomputable def page0 : List Op := [
  .pay ⟨16,[0,0,0,0,0,1,3,7,4,6,3,6,6,3,3,4],3,13,[]⟩
]
noncomputable def out0 : List Frame := []
theorem check0 : run base page0 [initial] = some out0 := by decide +kernel

noncomputable def pages : List (List Op) := [page0]
theorem certified : Certified base pages :=
  ⟨by decide +kernel, .more check0 (.nil)⟩
end Heavy.AllLow.R_49
namespace Heavy.AllLow.R_50
set_option maxHeartbeats 6000000
set_option maxRecDepth 16384
noncomputable def base : List Nat := [5440,6784,11008,33216,52224,61440]

noncomputable def page0 : List Op := [
  .pay ⟨18,[0,0,0,0,0,0,5,5,5,5,5,5,5,5,5,5],3,15,[]⟩
]
noncomputable def out0 : List Frame := []
theorem check0 : run base page0 [initial] = some out0 := by decide +kernel

noncomputable def pages : List (List Op) := [page0]
theorem certified : Certified base pages :=
  ⟨by decide +kernel, .more check0 (.nil)⟩
end Heavy.AllLow.R_50
namespace Heavy.AllLow.R_51
set_option maxHeartbeats 6000000
set_option maxRecDepth 16384
noncomputable def base : List Nat := [5440,6784,11008,33376,52224,61440]

noncomputable def page0 : List Op := [
  .pay ⟨259,[0,0,0,0,0,24,58,78,58,102,58,102,85,51,51,75],48,211,[]⟩
]
noncomputable def out0 : List Frame := []
theorem check0 : run base page0 [initial] = some out0 := by decide +kernel

noncomputable def pages : List (List Op) := [page0]
theorem certified : Certified base pages :=
  ⟨by decide +kernel, .more check0 (.nil)⟩
end Heavy.AllLow.R_51
namespace Heavy.AllLow.R_52
set_option maxHeartbeats 6000000
set_option maxRecDepth 16384
noncomputable def base : List Nat := [5440,6784,24768,41728,52224,61440]

noncomputable def page0 : List Op := [
  .pay ⟨52,[0,0,0,0,0,0,13,13,13,13,13,13,13,17,17,17],9,43,[]⟩
]
noncomputable def out0 : List Frame := []
theorem check0 : run base page0 [initial] = some out0 := by decide +kernel

noncomputable def pages : List (List Op) := [page0]
theorem certified : Certified base pages :=
  ⟨by decide +kernel, .more check0 (.nil)⟩
end Heavy.AllLow.R_52
namespace Heavy.AllLow.R_53
set_option maxHeartbeats 6000000
set_option maxRecDepth 16384
noncomputable def base : List Nat := [5440,6784,25344,44032,52224,61440]

noncomputable def page0 : List Op := [
  .pay ⟨156,[0,0,0,0,0,0,31,31,35,35,51,51,39,43,43,59],31,125,[]⟩
]
noncomputable def out0 : List Frame := []
theorem check0 : run base page0 [initial] = some out0 := by decide +kernel

noncomputable def pages : List (List Op) := [page0]
theorem certified : Certified base pages :=
  ⟨by decide +kernel, .more check0 (.nil)⟩
end Heavy.AllLow.R_53
namespace Heavy.AllLow.R_54
set_option maxHeartbeats 6000000
set_option maxRecDepth 16384
noncomputable def base : List Nat := [5440,6784,32992,41728,52224,61440]

noncomputable def page0 : List Op := [
  .pay ⟨59,[0,0,0,0,0,4,15,15,11,11,11,11,22,21,21,25],12,47,[]⟩
]
noncomputable def out0 : List Frame := []
theorem check0 : run base page0 [initial] = some out0 := by decide +kernel

noncomputable def pages : List (List Op) := [page0]
theorem certified : Certified base pages :=
  ⟨by decide +kernel, .more check0 (.nil)⟩
end Heavy.AllLow.R_54
namespace Heavy.AllLow.R_55
set_option maxHeartbeats 6000000
set_option maxRecDepth 16384
noncomputable def base : List Nat := [5440,6784,41152,49920,52224,61440]

noncomputable def page0 : List Op := [
  .pay ⟨65,[0,0,0,0,0,0,13,13,13,13,13,13,26,24,24,24],15,50,[]⟩
]
noncomputable def out0 : List Frame := []
theorem check0 : run base page0 [initial] = some out0 := by decide +kernel

noncomputable def pages : List (List Op) := [page0]
theorem certified : Certified base pages :=
  ⟨by decide +kernel, .more check0 (.nil)⟩
end Heavy.AllLow.R_55
namespace Heavy.AllLow.R_56
set_option maxHeartbeats 6000000
set_option maxRecDepth 16384
noncomputable def base : List Nat := [5440,9264,14848,41344,52224,61440]

noncomputable def page0 : List Op := [
  .pay ⟨170,[0,0,0,0,18,18,18,12,30,43,61,43,61,73,43,55],36,134,[]⟩
]
noncomputable def out0 : List Frame := []
theorem check0 : run base page0 [initial] = some out0 := by decide +kernel

noncomputable def pages : List (List Op) := [page0]
theorem certified : Certified base pages :=
  ⟨by decide +kernel, .more check0 (.nil)⟩
end Heavy.AllLow.R_56
namespace Heavy.AllLow.R_57
set_option maxHeartbeats 6000000
set_option maxRecDepth 16384
noncomputable def base : List Nat := [5440,9856,14848,49920,52224,61440]

noncomputable def page0 : List Op := [
  .pay ⟨193,[0,0,0,0,0,0,33,14,33,61,47,47,80,71,57,57],42,151,[]⟩
]
noncomputable def out0 : List Frame := []
theorem check0 : run base page0 [initial] = some out0 := by decide +kernel

noncomputable def pages : List (List Op) := [page0]
theorem certified : Certified base pages :=
  ⟨by decide +kernel, .more check0 (.nil)⟩
end Heavy.AllLow.R_57
namespace Heavy.AllLow.R_58
set_option maxHeartbeats 6000000
set_option maxRecDepth 16384
noncomputable def base : List Nat := [5440,10624,29184,36352,52224,61440]

noncomputable def page0 : List Op := [
  .pay ⟨11,[0,0,0,0,0,0,1,1,2,3,4,4,4,4,3,3],3,8,[]⟩
]
noncomputable def out0 : List Frame := []
theorem check0 : run base page0 [initial] = some out0 := by decide +kernel

noncomputable def pages : List (List Op) := [page0]
theorem certified : Certified base pages :=
  ⟨by decide +kernel, .more check0 (.nil)⟩
end Heavy.AllLow.R_58
namespace Heavy.AllLow.R_59
set_option maxHeartbeats 6000000
set_option maxRecDepth 16384
noncomputable def base : List Nat := [5440,11392,21120,36352,51456,61440]

noncomputable def page0 : List Op := [
  .enter 6184,
  .enter 6150,
  .pay ⟨128,[0,15,15,15,0,15,17,21,32,15,32,45,47,30,45,39],21,107,[6161]⟩,
  .image [1,0,2,3,4,5,6,7,8,9,10,11,12,13,14,15] [6150],
  .image [0,1,4,3,2,5,6,7,8,9,10,11,12,13,14,15] [6149,6150],
  .image [0,2,1,3,4,5,6,7,8,9,10,11,12,13,14,15] [6149,6162],
  .enter 17432,
  .pay ⟨514,[0,0,0,114,57,57,34,108,160,63,160,183,160,63,183,144],114,400,[]⟩,
  .image [0,1,2,5,4,3,6,7,8,9,10,11,12,13,14,15] [17432],
  .image [0,1,4,3,2,5,6,7,8,9,10,11,12,13,14,15] [17432,17456],
  .image [0,2,1,3,4,5,6,7,8,9,10,11,12,13,14,15] [17420,17444],
  .image [1,0,2,3,4,5,6,7,8,9,10,11,12,13,14,15] [17418,17442],
  .enter 8992,
  .pay ⟨92,[0,0,0,0,0,24,5,24,29,24,29,24,29,24,24,24],15,77,[]⟩,
  .image [0,1,2,5,4,3,6,7,8,9,10,11,12,13,14,15] [8992],
  .enter 32968,
  .pay ⟨195,[0,0,0,48,0,3,45,45,45,34,56,59,58,35,58,69],33,162,[]⟩,
  .image [0,1,2,5,4,3,6,7,8,9,10,11,12,13,14,15] [32968],
  .pay ⟨332,[0,0,0,45,0,45,41,57,86,45,86,123,119,66,111,99],90,275,[]⟩,
  .image [0,1,3,2,4,5,6,7,8,9,10,11,12,13,14,15] [6184],
  .image [0,1,2,3,5,4,6,7,8,9,10,11,12,13,14,15] [6180,6184],
  .image [0,1,2,3,4,5,6,7,8,13,12,14,10,9,11,15] [6164,6168,6180,6184],
  .image [0,2,1,3,4,5,6,7,8,9,10,11,12,13,14,15] [6164,6180,17428,17444],
  .image [0,1,2,4,3,5,6,7,8,9,10,11,12,13,14,15] [6162,6164,6184,17426,17428,17448],
  .image [1,0,2,3,4,5,6,7,8,9,10,11,12,13,14,15] [6154,6162,6178,17418,17426,17442],
  .image [0,1,3,2,4,5,6,7,8,9,10,11,12,13,14,15] [6153,6154,17417,17418],
  .image [0,2,1,3,4,5,6,7,8,9,10,11,12,13,14,15] [6149,17413],
  .enter 32992,
  .pay ⟨228,[0,0,0,0,0,54,54,54,54,40,68,68,67,41,67,81],39,189,[]⟩,
  .image [0,1,2,3,5,4,6,7,8,9,10,11,12,13,14,15] [32992],
  .image [0,1,2,4,3,5,6,7,8,9,10,11,12,13,14,15] [32976],
  .image [0,1,3,2,4,5,6,7,8,9,10,11,12,13,14,15] [32968],
  .image [0,2,1,3,4,5,6,7,8,9,10,11,12,13,14,15] [32964],
  .image [1,0,2,3,4,5,6,7,8,9,10,11,12,13,14,15] [32962],
  .enter 8976,
  .pay ⟨92,[0,0,0,0,24,0,5,24,29,24,29,24,29,24,24,24],15,77,[]⟩,
  .image [0,1,2,4,3,5,6,7,8,9,10,11,12,13,14,15] [8976],
  .image [0,1,3,2,4,5,6,7,8,9,10,11,12,13,14,15] [8968],
  .image [0,2,1,3,4,5,6,7,8,9,10,11,12,13,14,15] [8964],
  .image [1,0,2,3,4,5,6,7,8,9,10,11,12,13,14,15] [8962],
  .image [0,1,2,3,5,4,6,7,8,9,10,11,12,13,14,15] [8976],
  .enter 6224,
  .pay ⟨669,[0,0,0,0,260,0,260,139,130,74,147,277,293,106,163,171],99,570,[]⟩,
  .image [0,1,2,4,3,5,6,7,8,9,10,11,12,13,14,15] [6224],
  .image [0,1,2,3,4,5,6,7,8,13,12,14,10,9,11,15] [6216,6224],
  .image [0,1,3,2,4,5,6,7,8,9,10,11,12,13,14,15] [6216,17480],
  .image [0,2,1,3,4,5,6,7,8,9,10,11,12,13,14,15] [6212,17476],
  .image [1,0,2,3,4,5,6,7,8,9,10,11,12,13,14,15] [6210,17474],
  .image [0,1,2,3,5,4,6,7,8,9,10,11,12,13,14,15] [6224,17488],
  .enter 9024,
  .pay ⟨37,[0,0,0,0,0,0,10,7,10,10,10,10,10,10,10,13],7,30,[]⟩,
  .pay ⟨17,[0,0,0,0,0,0,2,3,5,3,5,6,5,3,6,6],6,14,[]⟩
]
noncomputable def out0 : List Frame := []
theorem check0 : run base page0 [initial] = some out0 := by decide +kernel

noncomputable def pages : List (List Op) := [page0]
theorem certified : Certified base pages :=
  ⟨by decide +kernel, .more check0 (.nil)⟩
end Heavy.AllLow.R_59
namespace Heavy.AllLow.R_60
set_option maxHeartbeats 6000000
set_option maxRecDepth 16384
noncomputable def base : List Nat := [5440,11392,36352,41056,51456,61440]

noncomputable def page0 : List Op := [
  .pay ⟨304,[0,0,0,0,0,69,70,24,70,69,94,93,70,93,69,138],72,232,[]⟩
]
noncomputable def out0 : List Frame := []
theorem check0 : run base page0 [initial] = some out0 := by decide +kernel

noncomputable def pages : List (List Op) := [page0]
theorem certified : Certified base pages :=
  ⟨by decide +kernel, .more check0 (.nil)⟩
end Heavy.AllLow.R_60
namespace Heavy.AllLow.R_61
set_option maxHeartbeats 6000000
set_option maxRecDepth 16384
noncomputable def base : List Nat := [5440,11776,39040,41728,52224,61440]

noncomputable def page0 : List Op := [
  .pay ⟨31,[0,0,0,0,0,0,5,3,5,8,13,11,8,8,8,11],7,24,[]⟩
]
noncomputable def out0 : List Frame := []
theorem check0 : run base page0 [initial] = some out0 := by decide +kernel

noncomputable def pages : List (List Op) := [page0]
theorem certified : Certified base pages :=
  ⟨by decide +kernel, .more check0 (.nil)⟩
end Heavy.AllLow.R_61
namespace Heavy.AllLow.R_62
set_option maxHeartbeats 6000000
set_option maxRecDepth 16384
noncomputable def base : List Nat := [5440,14464,19968,36352,57600,61440]

noncomputable def page0 : List Op := [
  .pay ⟨40,[0,0,0,0,0,0,5,1,5,12,17,13,13,13,12,12],10,30,[]⟩
]
noncomputable def out0 : List Frame := []
theorem check0 : run base page0 [initial] = some out0 := by decide +kernel

noncomputable def pages : List (List Op) := [page0]
theorem certified : Certified base pages :=
  ⟨by decide +kernel, .more check0 (.nil)⟩
end Heavy.AllLow.R_62
namespace Heavy.AllLow.R_63
set_option maxHeartbeats 6000000
set_option maxRecDepth 16384
noncomputable def base : List Nat := [5440,14848,17088,41344,52224,61440]

noncomputable def page0 : List Op := [
  .pay ⟨18,[0,0,0,0,0,0,5,5,5,5,5,5,5,5,5,5],3,15,[]⟩
]
noncomputable def out0 : List Frame := []
theorem check0 : run base page0 [initial] = some out0 := by decide +kernel

noncomputable def pages : List (List Op) := [page0]
theorem certified : Certified base pages :=
  ⟨by decide +kernel, .more check0 (.nil)⟩
end Heavy.AllLow.R_63
namespace Heavy.AllLow.R_64
set_option maxHeartbeats 6000000
set_option maxRecDepth 16384
noncomputable def base : List Nat := [5440,14848,17184,41344,52224,61440]

noncomputable def page0 : List Op := [
  .pay ⟨70,[0,0,0,0,0,14,14,1,15,14,14,13,27,27,27,27],15,55,[]⟩
]
noncomputable def out0 : List Frame := []
theorem check0 : run base page0 [initial] = some out0 := by decide +kernel

noncomputable def pages : List (List Op) := [page0]
theorem certified : Certified base pages :=
  ⟨by decide +kernel, .more check0 (.nil)⟩
end Heavy.AllLow.R_64
namespace Heavy.AllLow.R_65
set_option maxHeartbeats 6000000
set_option maxRecDepth 16384
noncomputable def base : List Nat := [5440,14848,33376,41344,52224,61440]

noncomputable def page0 : List Op := [
  .pay ⟨106,[0,0,0,0,0,21,22,1,22,21,21,20,41,41,40,42],23,83,[]⟩
]
noncomputable def out0 : List Frame := []
theorem check0 : run base page0 [initial] = some out0 := by decide +kernel

noncomputable def pages : List (List Op) := [page0]
theorem certified : Certified base pages :=
  ⟨by decide +kernel, .more check0 (.nil)⟩
end Heavy.AllLow.R_65
namespace Heavy.AllLow.R_66
set_option maxHeartbeats 6000000
set_option maxRecDepth 16384
noncomputable def base : List Nat := [5440,18048,36352,41152,51456,61440]

noncomputable def page0 : List Op := [
  .pay ⟨92,[0,0,0,0,0,0,19,18,18,35,36,35,19,19,18,36],20,72,[]⟩
]
noncomputable def out0 : List Frame := []
theorem check0 : run base page0 [initial] = some out0 := by decide +kernel

noncomputable def pages : List (List Op) := [page0]
theorem certified : Certified base pages :=
  ⟨by decide +kernel, .more check0 (.nil)⟩
end Heavy.AllLow.R_66
namespace Heavy.AllLow.R_67
set_option maxHeartbeats 6000000
set_option maxRecDepth 16384
noncomputable def base : List Nat := [5440,25152,36352,42112,51456,61440]

noncomputable def page0 : List Op := [
  .pay ⟨21,[0,0,0,0,0,0,5,0,5,5,6,5,5,5,9,10],6,15,[]⟩
]
noncomputable def out0 : List Frame := []
theorem check0 : run base page0 [initial] = some out0 := by decide +kernel

noncomputable def pages : List (List Op) := [page0]
theorem certified : Certified base pages :=
  ⟨by decide +kernel, .more check0 (.nil)⟩
end Heavy.AllLow.R_67
namespace Heavy.AllLow.R_68
set_option maxHeartbeats 6000000
set_option maxRecDepth 16384
noncomputable def base : List Nat := [5440,27648,35200,36352,49248,61440]

noncomputable def page0 : List Op := [
  .pay ⟨116,[0,0,0,0,0,12,21,9,18,34,43,43,34,25,37,46],27,89,[]⟩
]
noncomputable def out0 : List Frame := []
theorem check0 : run base page0 [initial] = some out0 := by decide +kernel

noncomputable def pages : List (List Op) := [page0]
theorem certified : Certified base pages :=
  ⟨by decide +kernel, .more check0 (.nil)⟩
end Heavy.AllLow.R_68
namespace Heavy.AllLow.R_69
set_option maxHeartbeats 6000000
set_option maxRecDepth 16384
noncomputable def base : List Nat := [5504,5696,35456,41728,52224,61440]

noncomputable def page0 : List Op := [
  .pay ⟨114,[0,0,0,0,0,0,9,26,26,35,35,26,35,26,26,52],27,87,[]⟩
]
noncomputable def out0 : List Frame := []
theorem check0 : run base page0 [initial] = some out0 := by decide +kernel

noncomputable def pages : List (List Op) := [page0]
theorem certified : Certified base pages :=
  ⟨by decide +kernel, .more check0 (.nil)⟩
end Heavy.AllLow.R_69
namespace Heavy.AllLow.R_70
set_option maxHeartbeats 6000000
set_option maxRecDepth 16384
noncomputable def base : List Nat := [5504,6720,10880,49920,52224,61440]

noncomputable def page0 : List Op := [
  .pay ⟨148,[0,0,0,0,0,0,14,66,33,47,33,47,40,40,40,40],28,120,[]⟩
]
noncomputable def out0 : List Frame := []
theorem check0 : run base page0 [initial] = some out0 := by decide +kernel

noncomputable def pages : List (List Op) := [page0]
theorem certified : Certified base pages :=
  ⟨by decide +kernel, .more check0 (.nil)⟩
end Heavy.AllLow.R_70
namespace Heavy.AllLow.R_71
set_option maxHeartbeats 6000000
set_option maxRecDepth 16384
noncomputable def base : List Nat := [5504,6912,27648,36352,49536,61440]

noncomputable def page0 : List Op := [
  .pay ⟨18,[0,0,0,0,0,0,0,5,5,5,5,5,5,5,5,5],3,15,[]⟩
]
noncomputable def out0 : List Frame := []
theorem check0 : run base page0 [initial] = some out0 := by decide +kernel

noncomputable def pages : List (List Op) := [page0]
theorem certified : Certified base pages :=
  ⟨by decide +kernel, .more check0 (.nil)⟩
end Heavy.AllLow.R_71
namespace Heavy.AllLow.R_72
set_option maxHeartbeats 6000000
set_option maxRecDepth 16384
noncomputable def base : List Nat := [5504,10880,32992,49920,52224,61440]

noncomputable def page0 : List Op := [
  .pay ⟨109,[0,0,0,0,0,7,7,61,27,27,27,27,27,27,27,34],21,88,[]⟩
]
noncomputable def out0 : List Frame := []
theorem check0 : run base page0 [initial] = some out0 := by decide +kernel

noncomputable def pages : List (List Op) := [page0]
theorem certified : Certified base pages :=
  ⟨by decide +kernel, .more check0 (.nil)⟩
end Heavy.AllLow.R_72
