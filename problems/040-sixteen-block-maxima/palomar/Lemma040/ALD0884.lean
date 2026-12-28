module

public import Lemma040.Route

@[expose] public section

namespace Heavy.AllLow.R_884
set_option maxHeartbeats 6000000
set_option maxRecDepth 16384
noncomputable def base : List Nat := [11328,35200,36352,41008,49472,61440]

noncomputable def page0 : List Op := [
  .pay ⟨83,[0,0,0,0,10,10,21,0,21,21,21,21,11,21,32,42],20,63,[]⟩
]
noncomputable def out0 : List Frame := []
theorem check0 : run base page0 [initial] = some out0 := by decide +kernel

noncomputable def pages : List (List Op) := [page0]
theorem certified : Certified base pages :=
  ⟨by decide +kernel, .more check0 (.nil)⟩
end Heavy.AllLow.R_884
namespace Heavy.AllLow.R_885
set_option maxHeartbeats 6000000
set_option maxRecDepth 16384
noncomputable def base : List Nat := [11392,17056,21568,36352,51456,61440]

noncomputable def page0 : List Op := [
  .pay ⟨210,[0,0,0,0,0,35,62,39,23,39,66,66,62,39,97,62],47,163,[]⟩
]
noncomputable def out0 : List Frame := []
theorem check0 : run base page0 [initial] = some out0 := by decide +kernel

noncomputable def pages : List (List Op) := [page0]
theorem certified : Certified base pages :=
  ⟨by decide +kernel, .more check0 (.nil)⟩
end Heavy.AllLow.R_885
namespace Heavy.AllLow.R_886
set_option maxHeartbeats 6000000
set_option maxRecDepth 16384
noncomputable def base : List Nat := [11392,17056,36352,37056,51456,61440]

noncomputable def page0 : List Op := [
  .pay ⟨75,[0,0,0,0,0,14,27,28,5,14,14,19,27,14,19,32],15,60,[]⟩
]
noncomputable def out0 : List Frame := []
theorem check0 : run base page0 [initial] = some out0 := by decide +kernel

noncomputable def pages : List (List Op) := [page0]
theorem certified : Certified base pages :=
  ⟨by decide +kernel, .more check0 (.nil)⟩
end Heavy.AllLow.R_886
namespace Heavy.AllLow.R_887
set_option maxHeartbeats 6000000
set_option maxRecDepth 16384
noncomputable def base : List Nat := [11392,17088,36352,41056,51456,61440]

noncomputable def page0 : List Op := [
  .enter 32914,
  .enter 32908,
  .pay ⟨82,[0,12,12,12,12,15,16,25,12,22,21,27,12,21,19,30],3,67,[]⟩,
  .image [2,1,0,3,4,5,6,7,8,9,10,11,12,13,14,15] [32908],
  .image [0,1,3,2,4,5,6,7,8,9,10,11,12,13,14,15] [32905],
  .enter 6210,
  .pay ⟨111,[0,22,0,0,5,8,27,24,17,19,19,36,22,32,41,44],21,90,[]⟩,
  .image [0,4,2,3,1,5,6,7,8,9,10,11,12,13,14,15] [6210],
  .enter 8976,
  .pay ⟨259,[0,18,0,0,60,33,58,67,60,67,60,78,24,75,67,93],39,220,[]⟩,
  .image [0,4,2,3,1,5,6,7,8,9,10,11,12,13,14,15] [8976],
  .enter 17442,
  .pay ⟨8,[0,2,0,0,1,2,2,2,1,2,2,2,1,2,2,3],1,7,[]⟩,
  .image [0,4,2,3,1,5,6,7,8,9,10,11,12,13,14,15] [17442],
  .enter 6304,
  .pay ⟨386,[0,41,0,0,41,83,84,124,13,81,83,96,83,86,97,180],82,304,[]⟩,
  .pay ⟨1187,[0,162,0,0,162,117,266,311,117,227,201,318,117,357,383,552],324,980,[]⟩,
  .image [1,0,2,3,4,5,6,7,8,9,10,11,12,13,14,15] [32914],
  .image [0,1,2,4,3,5,6,7,8,9,10,11,12,13,14,15] [32913,32914],
  .image [0,2,1,3,4,5,6,7,8,9,10,11,12,13,14,15] [32906,32914],
  .image [0,1,3,2,4,5,6,7,8,9,10,11,12,13,14,15] [32905,32906,32916],
  .image [0,2,1,3,4,5,6,7,8,9,10,11,12,13,14,15] [32901],
  .enter 6224,
  .pay ⟨39,[0,0,0,0,7,3,10,8,7,7,7,14,7,10,14,16],8,31,[]⟩,
  .image [0,1,2,4,3,5,6,7,8,9,10,11,12,13,14,15] [6224],
  .image [0,1,3,2,4,5,6,7,8,9,10,11,12,13,14,15] [6216],
  .image [0,2,1,3,4,5,6,7,8,9,10,11,12,13,14,15] [6212],
  .image [1,0,2,3,4,5,6,7,8,9,10,11,12,13,14,15] [6210],
  .enter 6464,
  .pay ⟨184,[0,0,0,0,0,6,41,35,35,38,29,64,35,67,70,70],44,140,[]⟩,
  .enter 8962,
  .pay ⟨259,[0,51,0,0,0,24,58,58,51,85,78,78,24,75,58,102],48,211,[]⟩,
  .image [1,0,2,3,4,5,6,7,8,9,10,11,12,13,14,15] [8962],
  .image [0,2,1,3,4,5,6,7,8,9,10,11,12,13,14,15] [8962],
  .image [0,1,3,2,4,5,6,7,8,9,10,11,12,13,14,15] [8964],
  .image [0,1,2,4,3,5,6,7,8,9,10,11,12,13,14,15] [8968],
  .enter 32944,
  .pay ⟨24,[0,0,0,0,7,7,6,7,0,6,6,6,0,6,6,12],5,19,[]⟩,
  .image [0,1,2,4,3,5,6,7,8,9,10,11,12,13,14,15] [32944],
  .image [0,1,3,2,4,5,6,7,8,9,10,11,12,13,14,15] [32936],
  .image [0,2,1,3,4,5,6,7,8,9,10,11,12,13,14,15] [32932],
  .image [1,0,2,3,4,5,6,7,8,9,10,11,12,13,14,15] [32930],
  .enter 5440,
  .pay ⟨196,[0,0,0,0,0,17,49,32,49,32,49,51,49,68,83,68],47,149,[]⟩,
  .enter 8992,
  .pay ⟨284,[0,0,0,0,0,72,65,65,72,72,79,79,17,89,82,96],51,233,[]⟩,
  .enter 6240,
  .pay ⟨187,[0,0,0,0,0,48,48,41,9,41,48,57,48,55,57,64],34,153,[]⟩,
  .enter 17441,
  .pay ⟨65,[12,0,0,0,0,12,13,15,12,13,17,17,11,16,24,26],12,53,[]⟩,
  .image [1,0,2,3,4,5,6,7,8,9,10,11,12,13,14,15] [17441],
  .image [0,2,1,3,4,5,6,7,8,9,10,11,12,13,14,15] [17442],
  .image [0,1,3,2,4,5,6,7,8,9,10,11,12,13,14,15] [17444],
  .image [0,1,2,4,3,5,6,7,8,9,10,11,12,13,14,15] [17448],
  .enter 17696,
  .pay ⟨86,[0,0,0,0,0,22,22,22,22,22,22,22,5,27,27,27],15,71,[]⟩,
  .enter 6304,
  .pay ⟨4,[0,0,0,0,0,1,1,1,0,1,1,1,1,1,1,2],1,3,[]⟩,
  .enter 18472,
  .pay ⟨98,[0,0,0,18,0,18,27,18,9,18,18,36,9,27,36,36],26,81,[]⟩,
  .image [0,1,3,2,4,5,6,7,8,9,10,11,12,13,14,15] [18472],
  .image [0,2,1,3,4,5,6,7,8,9,10,11,12,13,14,15] [18468],
  .image [1,0,2,3,4,5,6,7,8,9,10,11,12,13,14,15] [18466],
  .image [0,1,2,4,3,5,6,7,8,9,10,11,12,13,14,15] [18472],
  .enter 33154
]
noncomputable def out0 : List Frame := [⟨[33154],[],[18480,18465,18466,18468,18472,6304,17696,17456,17448,17444,17442,17441,6240,8992,5440,32929,32930,32932,32936,32944,8976,8968,8964,8961,8962,6464,6209,6210,6212,6216,6224,32899,32901,32902,32920,32908,32916,32905,32906,32913,32914],[]⟩,⟨[],[],[18480,18465,18466,18468,18472,6304,17696,17456,17448,17444,17442,17441,6240,8992,5440,32929,32930,32932,32936,32944,8976,8968,8964,8961,8962,6464,6209,6210,6212,6216,6224,32899,32901,32902,32920,32908,32916,32905,32906,32913,32914],[33154]⟩]
theorem check0 : run base page0 [initial] = some out0 := by decide +kernel

noncomputable def page1 : List Op := [
  .pay ⟨176,[0,21,0,0,0,9,35,47,32,35,34,45,22,56,59,76],53,145,[]⟩,
  .image [1,0,2,3,4,5,6,7,8,9,10,11,12,13,14,15] [33154],
  .image [0,2,1,3,4,5,6,7,8,9,10,11,12,13,14,15] [33154],
  .image [0,1,3,2,4,5,6,7,8,9,10,11,12,13,14,15] [33156],
  .image [0,1,2,4,3,5,6,7,8,9,10,11,12,13,14,15] [33160],
  .pay ⟨34,[0,0,0,0,0,0,6,6,3,7,7,10,6,12,15,16],12,28,[6688,33184]⟩
]
noncomputable def out1 : List Frame := []
theorem check1 : run base page1 out0 = some out1 := by decide +kernel

noncomputable def pages : List (List Op) := [page0,page1]
theorem certified : Certified base pages :=
  ⟨by decide +kernel, .more check0 (.more check1 (.nil))⟩
end Heavy.AllLow.R_887
namespace Heavy.AllLow.R_888
set_option maxHeartbeats 6000000
set_option maxRecDepth 16384
noncomputable def base : List Nat := [11392,17280,24672,41728,52224,61440]

noncomputable def page0 : List Op := [
  .pay ⟨62,[0,0,0,0,0,7,7,14,12,12,12,12,17,24,24,27],14,48,[]⟩
]
noncomputable def out0 : List Frame := []
theorem check0 : run base page0 [initial] = some out0 := by decide +kernel

noncomputable def pages : List (List Op) := [page0]
theorem certified : Certified base pages :=
  ⟨by decide +kernel, .more check0 (.nil)⟩
end Heavy.AllLow.R_888
namespace Heavy.AllLow.R_889
set_option maxHeartbeats 6000000
set_option maxRecDepth 16384
noncomputable def base : List Nat := [11392,17280,37056,41728,52224,61440]

noncomputable def page0 : List Op := [
  .pay ⟨66,[0,0,0,0,0,0,6,22,11,11,11,11,28,22,22,28],16,50,[]⟩
]
noncomputable def out0 : List Frame := []
theorem check0 : run base page0 [initial] = some out0 := by decide +kernel

noncomputable def pages : List (List Op) := [page0]
theorem certified : Certified base pages :=
  ⟨by decide +kernel, .more check0 (.nil)⟩
end Heavy.AllLow.R_889
namespace Heavy.AllLow.R_890
set_option maxHeartbeats 6000000
set_option maxRecDepth 16384
noncomputable def base : List Nat := [11392,17488,36352,41056,51456,61440]

noncomputable def page0 : List Op := [
  .enter 9480,
  .pay ⟨309,[0,0,0,39,49,26,65,39,39,49,127,88,49,104,88,114],68,241,[]⟩,
  .image [0,1,3,2,4,5,6,7,8,9,10,11,12,13,14,15] [9480],
  .image [0,2,1,3,4,5,6,7,8,9,10,11,12,13,14,15] [9476],
  .image [1,0,2,3,4,5,6,7,8,9,10,11,12,13,14,15] [9474],
  .enter 6216,
  .pay ⟨138,[0,0,0,21,21,21,42,23,23,2,44,46,23,44,44,46],27,111,[]⟩,
  .image [0,1,3,2,4,5,6,7,8,9,10,11,12,13,14,15] [6216],
  .image [0,2,1,3,4,5,6,7,8,9,10,11,12,13,14,15] [6212],
  .image [1,0,2,3,4,5,6,7,8,9,10,11,12,13,14,15] [6210],
  .enter 32914,
  .pay ⟨266,[0,39,0,0,59,33,53,48,9,81,101,90,33,66,53,114],51,215,[]⟩,
  .image [1,0,2,3,4,5,6,7,8,9,10,11,12,13,14,15] [32914],
  .image [0,2,1,3,4,5,6,7,8,9,10,11,12,13,14,15] [32914],
  .image [0,1,3,2,4,5,6,7,8,9,10,11,12,13,14,15] [32916],
  .enter 17442,
  .pay ⟨105,[0,14,0,0,14,17,17,17,3,17,45,34,17,34,31,37],23,82,[]⟩,
  .image [1,0,2,3,4,5,6,7,8,9,10,11,12,13,14,15] [17442],
  .image [0,2,1,3,4,5,6,7,8,9,10,11,12,13,14,15] [17442],
  .image [0,1,3,2,4,5,6,7,8,9,10,11,12,13,14,15] [17444],
  .enter 8976,
  .pay ⟨214,[0,0,0,0,40,27,40,54,27,27,67,54,54,81,67,81],39,175,[]⟩,
  .enter 17056,
  .pay ⟨71,[0,0,0,0,13,13,13,13,12,13,20,19,12,19,25,31],14,57,[]⟩,
  .enter 5408,
  .pay ⟨149,[0,0,0,0,19,22,35,19,22,41,60,60,22,35,35,57],32,117,[]⟩,
  .enter 33804,
  .enter 18468,
  .pay ⟨80,[0,0,14,5,14,14,14,9,5,10,24,24,23,23,28,29],14,66,[]⟩,
  .image [0,1,3,2,4,5,6,7,8,9,10,11,12,13,14,15] [18468],
  .pay ⟨46,[0,0,0,0,7,4,9,7,5,9,16,16,9,13,14,20],12,36,[]⟩,
  .image [0,2,1,3,4,5,6,7,8,9,10,11,12,13,14,15] [33804],
  .image [1,0,2,3,4,5,6,7,8,9,10,11,12,13,14,15] [33802],
  .image [0,1,3,2,4,5,6,7,8,9,10,11,12,13,14,15] [33801,33802],
  .image [0,2,1,3,4,5,6,7,8,9,10,11,12,13,14,15] [33797],
  .pay ⟨46,[0,0,0,0,7,4,9,7,7,7,14,16,9,13,16,20],12,36,[]⟩
]
noncomputable def out0 : List Frame := []
theorem check0 : run base page0 [initial] = some out0 := by decide +kernel

noncomputable def pages : List (List Op) := [page0]
theorem certified : Certified base pages :=
  ⟨by decide +kernel, .more check0 (.nil)⟩
end Heavy.AllLow.R_890
namespace Heavy.AllLow.R_891
set_option maxHeartbeats 6000000
set_option maxRecDepth 16384
noncomputable def base : List Nat := [11392,17504,36352,37056,51456,61440]

noncomputable def page0 : List Op := [
  .pay ⟨35,[0,0,0,0,0,5,7,9,2,9,14,11,11,9,9,13],8,27,[]⟩
]
noncomputable def out0 : List Frame := []
theorem check0 : run base page0 [initial] = some out0 := by decide +kernel

noncomputable def pages : List (List Op) := [page0]
theorem certified : Certified base pages :=
  ⟨by decide +kernel, .more check0 (.nil)⟩
end Heavy.AllLow.R_891
namespace Heavy.AllLow.R_892
set_option maxHeartbeats 6000000
set_option maxRecDepth 16384
noncomputable def base : List Nat := [11392,17568,21568,36352,51456,61440]

noncomputable def page0 : List Op := [
  .pay ⟨41,[0,0,0,0,0,1,9,10,1,9,19,19,10,10,11,11],11,30,[]⟩
]
noncomputable def out0 : List Frame := []
theorem check0 : run base page0 [initial] = some out0 := by decide +kernel

noncomputable def pages : List (List Op) := [page0]
theorem certified : Certified base pages :=
  ⟨by decide +kernel, .more check0 (.nil)⟩
end Heavy.AllLow.R_892
namespace Heavy.AllLow.R_893
set_option maxHeartbeats 6000000
set_option maxRecDepth 16384
noncomputable def base : List Nat := [11392,19712,25152,36352,41248,61440]

noncomputable def page0 : List Op := [
  .pay ⟨110,[0,0,0,0,0,11,11,18,22,22,40,40,22,44,33,33],26,84,[]⟩
]
noncomputable def out0 : List Frame := []
theorem check0 : run base page0 [initial] = some out0 := by decide +kernel

noncomputable def pages : List (List Op) := [page0]
theorem certified : Certified base pages :=
  ⟨by decide +kernel, .more check0 (.nil)⟩
end Heavy.AllLow.R_893
namespace Heavy.AllLow.R_894
set_option maxHeartbeats 6000000
set_option maxRecDepth 16384
noncomputable def base : List Nat := [11392,21120,32992,36352,51456,61440]

noncomputable def page0 : List Op := [
  .pay ⟨132,[0,0,0,0,0,50,50,50,8,25,25,33,25,25,33,58],24,108,[]⟩
]
noncomputable def out0 : List Frame := []
theorem check0 : run base page0 [initial] = some out0 := by decide +kernel

noncomputable def pages : List (List Op) := [page0]
theorem certified : Certified base pages :=
  ⟨by decide +kernel, .more check0 (.nil)⟩
end Heavy.AllLow.R_894
namespace Heavy.AllLow.R_895
set_option maxHeartbeats 6000000
set_option maxRecDepth 16384
noncomputable def base : List Nat := [11392,21568,32992,36352,51456,61440]

noncomputable def page0 : List Op := [
  .pay ⟨5,[0,0,0,0,0,1,1,1,0,2,2,2,1,1,1,2],1,4,[]⟩
]
noncomputable def out0 : List Frame := []
theorem check0 : run base page0 [initial] = some out0 := by decide +kernel

noncomputable def pages : List (List Op) := [page0]
theorem certified : Certified base pages :=
  ⟨by decide +kernel, .more check0 (.nil)⟩
end Heavy.AllLow.R_895
namespace Heavy.AllLow.R_896
set_option maxHeartbeats 6000000
set_option maxRecDepth 16384
noncomputable def base : List Nat := [11392,32920,36352,41056,51456,61440]

noncomputable def page0 : List Op := [
  .pay ⟨185,[0,0,0,48,48,19,19,48,3,48,48,51,29,48,32,99],38,147,[]⟩
]
noncomputable def out0 : List Frame := []
theorem check0 : run base page0 [initial] = some out0 := by decide +kernel

noncomputable def pages : List (List Op) := [page0]
theorem certified : Certified base pages :=
  ⟨by decide +kernel, .more check0 (.nil)⟩
end Heavy.AllLow.R_896
namespace Heavy.AllLow.R_897
set_option maxHeartbeats 6000000
set_option maxRecDepth 16384
noncomputable def base : List Nat := [11520,14848,17216,33664,52224,61440]

noncomputable def page0 : List Op := [
  .pay ⟨58,[0,0,0,0,0,0,7,7,14,14,16,16,16,16,23,23],12,46,[]⟩
]
noncomputable def out0 : List Frame := []
theorem check0 : run base page0 [initial] = some out0 := by decide +kernel

noncomputable def pages : List (List Op) := [page0]
theorem certified : Certified base pages :=
  ⟨by decide +kernel, .more check0 (.nil)⟩
end Heavy.AllLow.R_897
namespace Heavy.AllLow.R_898
set_option maxHeartbeats 6000000
set_option maxRecDepth 16384
noncomputable def base : List Nat := [11520,14848,17280,33664,52224,61440]

noncomputable def page0 : List Op := [
  .pay ⟨18,[0,0,0,0,0,0,0,5,5,5,5,5,5,5,5,5],3,15,[]⟩
]
noncomputable def out0 : List Frame := []
theorem check0 : run base page0 [initial] = some out0 := by decide +kernel

noncomputable def pages : List (List Op) := [page0]
theorem certified : Certified base pages :=
  ⟨by decide +kernel, .more check0 (.nil)⟩
end Heavy.AllLow.R_898
namespace Heavy.AllLow.R_899
set_option maxHeartbeats 6000000
set_option maxRecDepth 16384
noncomputable def base : List Nat := [11520,14848,33600,33664,52224,61440]

noncomputable def page0 : List Op := [
  .pay ⟨39,[0,0,0,0,0,0,0,10,10,10,10,10,10,10,10,20],9,30,[]⟩
]
noncomputable def out0 : List Frame := []
theorem check0 : run base page0 [initial] = some out0 := by decide +kernel

noncomputable def pages : List (List Op) := [page0]
theorem certified : Certified base pages :=
  ⟨by decide +kernel, .more check0 (.nil)⟩
end Heavy.AllLow.R_899
namespace Heavy.AllLow.R_900
set_option maxHeartbeats 6000000
set_option maxRecDepth 16384
noncomputable def base : List Nat := [11520,17184,24768,43520,52224,61440]

noncomputable def page0 : List Op := [
  .pay ⟨57,[0,0,0,0,0,7,7,7,18,7,18,18,11,18,25,18],14,43,[]⟩
]
noncomputable def out0 : List Frame := []
theorem check0 : run base page0 [initial] = some out0 := by decide +kernel

noncomputable def pages : List (List Op) := [page0]
theorem certified : Certified base pages :=
  ⟨by decide +kernel, .more check0 (.nil)⟩
end Heavy.AllLow.R_900
namespace Heavy.AllLow.R_901
set_option maxHeartbeats 6000000
set_option maxRecDepth 16384
noncomputable def base : List Nat := [11520,17216,37248,43520,52224,61440]

noncomputable def page0 : List Op := [
  .pay ⟨119,[0,0,0,0,0,0,17,23,42,18,25,26,48,26,42,49],28,91,[]⟩
]
noncomputable def out0 : List Frame := []
theorem check0 : run base page0 [initial] = some out0 := by decide +kernel

noncomputable def pages : List (List Op) := [page0]
theorem certified : Certified base pages :=
  ⟨by decide +kernel, .more check0 (.nil)⟩
end Heavy.AllLow.R_901
namespace Heavy.AllLow.R_902
set_option maxHeartbeats 6000000
set_option maxRecDepth 16384
noncomputable def base : List Nat := [11520,17280,33120,45568,52224,61440]

noncomputable def page0 : List Op := [
  .pay ⟨60,[0,0,0,0,0,7,7,10,20,10,10,10,20,20,20,27],13,47,[]⟩
]
noncomputable def out0 : List Frame := []
theorem check0 : run base page0 [initial] = some out0 := by decide +kernel

noncomputable def pages : List (List Op) := [page0]
theorem certified : Certified base pages :=
  ⟨by decide +kernel, .more check0 (.nil)⟩
end Heavy.AllLow.R_902
namespace Heavy.AllLow.R_903
set_option maxHeartbeats 6000000
set_option maxRecDepth 16384
noncomputable def base : List Nat := [11520,17280,33216,45568,52224,61440]

noncomputable def page0 : List Op := [
  .pay ⟨98,[0,0,0,0,0,0,13,26,31,13,18,18,31,31,31,44],23,75,[]⟩
]
noncomputable def out0 : List Frame := []
theorem check0 : run base page0 [initial] = some out0 := by decide +kernel

noncomputable def pages : List (List Op) := [page0]
theorem certified : Certified base pages :=
  ⟨by decide +kernel, .more check0 (.nil)⟩
end Heavy.AllLow.R_903
namespace Heavy.AllLow.R_904
set_option maxHeartbeats 6000000
set_option maxRecDepth 16384
noncomputable def base : List Nat := [11520,21248,33216,43520,52224,61440]

noncomputable def page0 : List Op := [
  .pay ⟨33,[0,0,0,0,0,0,5,5,10,5,5,10,10,10,10,15],8,25,[]⟩
]
noncomputable def out0 : List Frame := []
theorem check0 : run base page0 [initial] = some out0 := by decide +kernel

noncomputable def pages : List (List Op) := [page0]
theorem certified : Certified base pages :=
  ⟨by decide +kernel, .more check0 (.nil)⟩
end Heavy.AllLow.R_904
namespace Heavy.AllLow.R_905
set_option maxHeartbeats 6000000
set_option maxRecDepth 16384
noncomputable def base : List Nat := [11520,24768,33184,43520,52224,61440]

noncomputable def page0 : List Op := [
  .pay ⟨158,[0,0,0,0,0,21,7,28,44,0,44,44,44,51,72,65],42,116,[]⟩
]
noncomputable def out0 : List Frame := []
theorem check0 : run base page0 [initial] = some out0 := by decide +kernel

noncomputable def pages : List (List Op) := [page0]
theorem certified : Certified base pages :=
  ⟨by decide +kernel, .more check0 (.nil)⟩
end Heavy.AllLow.R_905
namespace Heavy.AllLow.R_906
set_option maxHeartbeats 6000000
set_option maxRecDepth 16384
noncomputable def base : List Nat := [11520,33072,33216,45568,52224,61440]

noncomputable def page0 : List Op := [
  .pay ⟨106,[0,0,0,0,7,7,7,7,46,0,32,32,32,32,32,46],28,78,[]⟩
]
noncomputable def out0 : List Frame := []
theorem check0 : run base page0 [initial] = some out0 := by decide +kernel

noncomputable def pages : List (List Op) := [page0]
theorem certified : Certified base pages :=
  ⟨by decide +kernel, .more check0 (.nil)⟩
end Heavy.AllLow.R_906
namespace Heavy.AllLow.R_907
set_option maxHeartbeats 6000000
set_option maxRecDepth 16384
noncomputable def base : List Nat := [11776,14592,17280,38016,52224,61440]

noncomputable def page0 : List Op := [
  .pay ⟨18,[0,0,0,0,0,0,0,5,5,5,5,5,5,5,5,5],3,15,[]⟩
]
noncomputable def out0 : List Frame := []
theorem check0 : run base page0 [initial] = some out0 := by decide +kernel

noncomputable def pages : List (List Op) := [page0]
theorem certified : Certified base pages :=
  ⟨by decide +kernel, .more check0 (.nil)⟩
end Heavy.AllLow.R_907
namespace Heavy.AllLow.R_908
set_option maxHeartbeats 6000000
set_option maxRecDepth 16384
noncomputable def base : List Nat := [11776,14592,33600,38016,52224,61440]

noncomputable def page0 : List Op := [
  .pay ⟨39,[0,0,0,0,0,0,10,0,10,10,10,10,10,10,10,20],9,30,[]⟩
]
noncomputable def out0 : List Frame := []
theorem check0 : run base page0 [initial] = some out0 := by decide +kernel

noncomputable def pages : List (List Op) := [page0]
theorem certified : Certified base pages :=
  ⟨by decide +kernel, .more check0 (.nil)⟩
end Heavy.AllLow.R_908
namespace Heavy.AllLow.R_909
set_option maxHeartbeats 6000000
set_option maxRecDepth 16384
noncomputable def base : List Nat := [11776,16992,24960,37632,52224,61440]

noncomputable def page0 : List Op := [
  .pay ⟨90,[0,0,0,0,0,13,13,13,13,29,16,16,29,29,42,29],19,71,[]⟩
]
noncomputable def out0 : List Frame := []
theorem check0 : run base page0 [initial] = some out0 := by decide +kernel

noncomputable def pages : List (List Op) := [page0]
theorem certified : Certified base pages :=
  ⟨by decide +kernel, .more check0 (.nil)⟩
end Heavy.AllLow.R_909
namespace Heavy.AllLow.R_910
set_option maxHeartbeats 6000000
set_option maxRecDepth 16384
noncomputable def base : List Nat := [11776,17056,37632,41152,52224,61440]

noncomputable def page0 : List Op := [
  .pay ⟨178,[0,0,0,0,0,21,14,35,21,61,40,40,61,54,61,75],42,136,[]⟩
]
noncomputable def out0 : List Frame := []
theorem check0 : run base page0 [initial] = some out0 := by decide +kernel

noncomputable def pages : List (List Op) := [page0]
theorem certified : Certified base pages :=
  ⟨by decide +kernel, .more check0 (.nil)⟩
end Heavy.AllLow.R_910
namespace Heavy.AllLow.R_911
set_option maxHeartbeats 6000000
set_option maxRecDepth 16384
noncomputable def base : List Nat := [11776,17056,41152,49920,52224,61440]

noncomputable def page0 : List Op := [
  .pay ⟨150,[0,0,0,0,0,13,13,26,23,44,31,31,31,44,67,67],39,111,[]⟩
]
noncomputable def out0 : List Frame := []
theorem check0 : run base page0 [initial] = some out0 := by decide +kernel

noncomputable def pages : List (List Op) := [page0]
theorem certified : Certified base pages :=
  ⟨by decide +kernel, .more check0 (.nil)⟩
end Heavy.AllLow.R_911
namespace Heavy.AllLow.R_912
set_option maxHeartbeats 6000000
set_option maxRecDepth 16384
noncomputable def base : List Nat := [11776,17088,22784,41728,52224,61440]

noncomputable def page0 : List Op := [
  .pay ⟨89,[0,0,0,0,0,0,11,11,15,26,15,30,26,26,41,26],22,67,[]⟩
]
noncomputable def out0 : List Frame := []
theorem check0 : run base page0 [initial] = some out0 := by decide +kernel

noncomputable def pages : List (List Op) := [page0]
theorem certified : Certified base pages :=
  ⟨by decide +kernel, .more check0 (.nil)⟩
end Heavy.AllLow.R_912
namespace Heavy.AllLow.R_913
set_option maxHeartbeats 6000000
set_option maxRecDepth 16384
noncomputable def base : List Nat := [11776,17088,39040,41728,52224,61440]

noncomputable def page0 : List Op := [
  .pay ⟨84,[0,0,0,0,0,0,13,13,12,32,26,26,13,25,26,32],20,64,[]⟩
]
noncomputable def out0 : List Frame := []
theorem check0 : run base page0 [initial] = some out0 := by decide +kernel

noncomputable def pages : List (List Op) := [page0]
theorem certified : Certified base pages :=
  ⟨by decide +kernel, .more check0 (.nil)⟩
end Heavy.AllLow.R_913
namespace Heavy.AllLow.R_914
set_option maxHeartbeats 6000000
set_option maxRecDepth 16384
noncomputable def base : List Nat := [11776,17168,24672,41344,52224,61440]

noncomputable def page0 : List Op := [
  .pay ⟨79,[0,0,0,0,9,9,9,6,15,23,23,23,14,29,32,29],18,61,[]⟩
]
noncomputable def out0 : List Frame := []
theorem check0 : run base page0 [initial] = some out0 := by decide +kernel

noncomputable def pages : List (List Op) := [page0]
theorem certified : Certified base pages :=
  ⟨by decide +kernel, .more check0 (.nil)⟩
end Heavy.AllLow.R_914
namespace Heavy.AllLow.R_915
set_option maxHeartbeats 6000000
set_option maxRecDepth 16384
noncomputable def base : List Nat := [11776,17216,24736,33664,52224,61440]

noncomputable def page0 : List Op := [
  .pay ⟨170,[0,0,0,0,0,18,24,24,30,67,43,43,43,61,67,49],36,134,[]⟩
]
noncomputable def out0 : List Frame := []
theorem check0 : run base page0 [initial] = some out0 := by decide +kernel

noncomputable def pages : List (List Op) := [page0]
theorem certified : Certified base pages :=
  ⟨by decide +kernel, .more check0 (.nil)⟩
end Heavy.AllLow.R_915
namespace Heavy.AllLow.R_916
set_option maxHeartbeats 6000000
set_option maxRecDepth 16384
noncomputable def base : List Nat := [11776,17216,33328,41344,52224,61440]

noncomputable def page0 : List Op := [
  .pay ⟨170,[0,0,0,0,18,18,18,12,30,61,43,43,43,55,61,73],36,134,[]⟩
]
noncomputable def out0 : List Frame := []
theorem check0 : run base page0 [initial] = some out0 := by decide +kernel

noncomputable def pages : List (List Op) := [page0]
theorem certified : Certified base pages :=
  ⟨by decide +kernel, .more check0 (.nil)⟩
end Heavy.AllLow.R_916
namespace Heavy.AllLow.R_917
set_option maxHeartbeats 6000000
set_option maxRecDepth 16384
noncomputable def base : List Nat := [11776,21008,33376,33664,52224,61440]

noncomputable def page0 : List Op := [
  .pay ⟨50,[0,0,0,0,9,5,5,5,5,20,10,10,19,10,19,20],11,39,[]⟩
]
noncomputable def out0 : List Frame := []
theorem check0 : run base page0 [initial] = some out0 := by decide +kernel

noncomputable def pages : List (List Op) := [page0]
theorem certified : Certified base pages :=
  ⟨by decide +kernel, .more check0 (.nil)⟩
end Heavy.AllLow.R_917
namespace Heavy.AllLow.R_918
set_option maxHeartbeats 6000000
set_option maxRecDepth 16384
noncomputable def base : List Nat := [11776,21024,33600,33664,52224,61440]

noncomputable def page0 : List Op := [
  .pay ⟨89,[0,0,0,0,0,14,7,7,14,34,20,20,34,20,34,34],21,68,[]⟩
]
noncomputable def out0 : List Frame := []
theorem check0 : run base page0 [initial] = some out0 := by decide +kernel

noncomputable def pages : List (List Op) := [page0]
theorem certified : Certified base pages :=
  ⟨by decide +kernel, .more check0 (.nil)⟩
end Heavy.AllLow.R_918
namespace Heavy.AllLow.R_919
set_option maxHeartbeats 6000000
set_option maxRecDepth 16384
noncomputable def base : List Nat := [11776,24768,33600,33664,52224,61440]

noncomputable def page0 : List Op := [
  .pay ⟨8,[0,0,0,0,0,0,2,2,2,3,1,1,1,3,3,3],2,6,[]⟩
]
noncomputable def out0 : List Frame := []
theorem check0 : run base page0 [initial] = some out0 := by decide +kernel

noncomputable def pages : List (List Op) := [page0]
theorem certified : Certified base pages :=
  ⟨by decide +kernel, .more check0 (.nil)⟩
end Heavy.AllLow.R_919
namespace Heavy.AllLow.R_920
set_option maxHeartbeats 6000000
set_option maxRecDepth 16384
noncomputable def base : List Nat := [11776,24864,33600,33664,52224,61440]

noncomputable def page0 : List Op := [
  .pay ⟨178,[0,0,0,0,0,15,9,9,33,68,50,50,50,65,65,68],45,133,[]⟩
]
noncomputable def out0 : List Frame := []
theorem check0 : run base page0 [initial] = some out0 := by decide +kernel

noncomputable def pages : List (List Op) := [page0]
theorem certified : Certified base pages :=
  ⟨by decide +kernel, .more check0 (.nil)⟩
end Heavy.AllLow.R_920
namespace Heavy.AllLow.R_921
set_option maxHeartbeats 6000000
set_option maxRecDepth 16384
noncomputable def base : List Nat := [11776,24896,33376,33664,52224,61440]

noncomputable def page0 : List Op := [
  .pay ⟨52,[0,0,0,0,0,6,6,6,6,17,11,11,17,17,23,23],12,40,[]⟩
]
noncomputable def out0 : List Frame := []
theorem check0 : run base page0 [initial] = some out0 := by decide +kernel

noncomputable def pages : List (List Op) := [page0]
theorem certified : Certified base pages :=
  ⟨by decide +kernel, .more check0 (.nil)⟩
end Heavy.AllLow.R_921
namespace Heavy.AllLow.R_922
set_option maxHeartbeats 6000000
set_option maxRecDepth 16384
noncomputable def base : List Nat := [11776,33328,41152,49920,52224,61440]

noncomputable def page0 : List Op := [
  .pay ⟨150,[0,0,0,0,13,13,13,13,23,44,31,31,31,44,54,80],39,111,[]⟩
]
noncomputable def out0 : List Frame := []
theorem check0 : run base page0 [initial] = some out0 := by decide +kernel

noncomputable def pages : List (List Op) := [page0]
theorem certified : Certified base pages :=
  ⟨by decide +kernel, .more check0 (.nil)⟩
end Heavy.AllLow.R_922
namespace Heavy.AllLow.R_923
set_option maxHeartbeats 6000000
set_option maxRecDepth 16384
noncomputable def base : List Nat := [11776,33376,33664,40984,52224,61440]

noncomputable def page0 : List Op := [
  .pay ⟨146,[0,0,0,12,12,9,9,9,9,58,40,40,40,52,40,70],36,110,[]⟩
]
noncomputable def out0 : List Frame := []
theorem check0 : run base page0 [initial] = some out0 := by decide +kernel

noncomputable def pages : List (List Op) := [page0]
theorem certified : Certified base pages :=
  ⟨by decide +kernel, .more check0 (.nil)⟩
end Heavy.AllLow.R_923
namespace Heavy.AllLow.R_924
set_option maxHeartbeats 6000000
set_option maxRecDepth 16384
noncomputable def base : List Nat := [11776,33600,33664,41008,52224,61440]

noncomputable def page0 : List Op := [
  .pay ⟨128,[0,0,0,0,15,15,9,9,18,43,40,40,25,40,40,58],30,98,[]⟩
]
noncomputable def out0 : List Frame := []
theorem check0 : run base page0 [initial] = some out0 := by decide +kernel

noncomputable def pages : List (List Op) := [page0]
theorem certified : Certified base pages :=
  ⟨by decide +kernel, .more check0 (.nil)⟩
end Heavy.AllLow.R_924
namespace Heavy.AllLow.R_925
set_option maxHeartbeats 6000000
set_option maxRecDepth 16384
noncomputable def base : List Nat := [12672,16736,18048,34560,59392,61440]

noncomputable def page0 : List Op := [
  .pay ⟨43,[0,0,0,0,0,16,16,8,16,8,8,2,9,11,19,11],8,35,[]⟩
]
noncomputable def out0 : List Frame := []
theorem check0 : run base page0 [initial] = some out0 := by decide +kernel

noncomputable def pages : List (List Op) := [page0]
theorem certified : Certified base pages :=
  ⟨by decide +kernel, .more check0 (.nil)⟩
end Heavy.AllLow.R_925
namespace Heavy.AllLow.R_926
set_option maxHeartbeats 6000000
set_option maxRecDepth 16384
noncomputable def base : List Nat := [12672,19072,33984,34560,59392,61440]

noncomputable def page0 : List Op := [
  .pay ⟨5,[0,0,0,0,0,0,2,2,1,1,2,1,1,1,1,2],1,4,[]⟩
]
noncomputable def out0 : List Frame := []
theorem check0 : run base page0 [initial] = some out0 := by decide +kernel

noncomputable def pages : List (List Op) := [page0]
theorem certified : Certified base pages :=
  ⟨by decide +kernel, .more check0 (.nil)⟩
end Heavy.AllLow.R_926
namespace Heavy.AllLow.R_927
set_option maxHeartbeats 6000000
set_option maxRecDepth 16384
noncomputable def base : List Nat := [13056,17088,36352,42112,51456,61440]

noncomputable def page0 : List Op := [
  .pay ⟨370,[0,0,0,0,0,0,52,58,78,130,75,147,78,84,130,153],87,283,[]⟩
]
noncomputable def out0 : List Frame := []
theorem check0 : run base page0 [initial] = some out0 := by decide +kernel

noncomputable def pages : List (List Op) := [page0]
theorem certified : Certified base pages :=
  ⟨by decide +kernel, .more check0 (.nil)⟩
end Heavy.AllLow.R_927
namespace Heavy.AllLow.R_928
set_option maxHeartbeats 6000000
set_option maxRecDepth 16384
noncomputable def base : List Nat := [13328,19488,33984,34560,59392,61440]

noncomputable def page0 : List Op := [
  .pay ⟨26,[0,0,0,0,6,6,3,3,3,3,12,6,8,8,8,8],6,20,[]⟩
]
noncomputable def out0 : List Frame := []
theorem check0 : run base page0 [initial] = some out0 := by decide +kernel

noncomputable def pages : List (List Op) := [page0]
theorem certified : Certified base pages :=
  ⟨by decide +kernel, .more check0 (.nil)⟩
end Heavy.AllLow.R_928
namespace Heavy.AllLow.R_929
set_option maxHeartbeats 6000000
set_option maxRecDepth 16384
noncomputable def base : List Nat := [13376,16736,18048,34560,59392,61440]

noncomputable def page0 : List Op := [
  .pay ⟨59,[0,0,0,0,0,11,11,21,11,21,21,3,12,15,26,15],12,47,[]⟩
]
noncomputable def out0 : List Frame := []
theorem check0 : run base page0 [initial] = some out0 := by decide +kernel

noncomputable def pages : List (List Op) := [page0]
theorem certified : Certified base pages :=
  ⟨by decide +kernel, .more check0 (.nil)⟩
end Heavy.AllLow.R_929
