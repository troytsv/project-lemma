module

public import Lemma040.Route

@[expose] public section

namespace Heavy.AllLow.R_930
set_option maxHeartbeats 6000000
set_option maxRecDepth 16384
noncomputable def base : List Nat := [13376,19584,34912,36352,57600,61440]

noncomputable def page0 : List Op := [
  .pay ⟨170,[0,0,0,0,0,37,40,3,1,40,43,80,43,44,44,81],46,124,[]⟩
]
noncomputable def out0 : List Frame := []
theorem check0 : run base page0 [initial] = some out0 := by decide +kernel

noncomputable def pages : List (List Op) := [page0]
theorem certified : Certified base pages :=
  ⟨by decide +kernel, .more check0 (.nil)⟩
end Heavy.AllLow.R_930
namespace Heavy.AllLow.R_931
set_option maxHeartbeats 6000000
set_option maxRecDepth 16384
noncomputable def base : List Nat := [13440,17088,34560,43520,52224,61440]

noncomputable def page0 : List Op := [
  .pay ⟨365,[0,0,0,0,0,0,74,74,15,89,69,69,108,123,128,192],99,266,[]⟩
]
noncomputable def out0 : List Frame := []
theorem check0 : run base page0 [initial] = some out0 := by decide +kernel

noncomputable def pages : List (List Op) := [page0]
theorem certified : Certified base pages :=
  ⟨by decide +kernel, .more check0 (.nil)⟩
end Heavy.AllLow.R_931
namespace Heavy.AllLow.R_932
set_option maxHeartbeats 6000000
set_option maxRecDepth 16384
noncomputable def base : List Nat := [13440,17280,35008,41728,52224,61440]

noncomputable def page0 : List Op := [
  .pay ⟨98,[0,0,0,0,0,0,13,31,18,18,13,26,31,31,31,44],23,75,[]⟩
]
noncomputable def out0 : List Frame := []
theorem check0 : run base page0 [initial] = some out0 := by decide +kernel

noncomputable def pages : List (List Op) := [page0]
theorem certified : Certified base pages :=
  ⟨by decide +kernel, .more check0 (.nil)⟩
end Heavy.AllLow.R_932
namespace Heavy.AllLow.R_933
set_option maxHeartbeats 6000000
set_option maxRecDepth 16384
noncomputable def base : List Nat := [13440,32992,34560,43520,52224,61440]

noncomputable def page0 : List Op := [
  .pay ⟨170,[0,0,0,0,0,14,14,71,21,21,57,36,57,57,36,71],42,128,[]⟩
]
noncomputable def out0 : List Frame := []
theorem check0 : run base page0 [initial] = some out0 := by decide +kernel

noncomputable def pages : List (List Op) := [page0]
theorem certified : Certified base pages :=
  ⟨by decide +kernel, .more check0 (.nil)⟩
end Heavy.AllLow.R_933
namespace Heavy.AllLow.R_934
set_option maxHeartbeats 6000000
set_option maxRecDepth 16384
noncomputable def base : List Nat := [13568,17216,35200,43520,52224,61440]

noncomputable def page0 : List Op := [
  .pay ⟨62,[0,0,0,0,0,0,11,9,20,11,9,18,18,18,20,27],15,47,[]⟩
]
noncomputable def out0 : List Frame := []
theorem check0 : run base page0 [initial] = some out0 := by decide +kernel

noncomputable def pages : List (List Op) := [page0]
theorem certified : Certified base pages :=
  ⟨by decide +kernel, .more check0 (.nil)⟩
end Heavy.AllLow.R_934
namespace Heavy.AllLow.R_935
set_option maxHeartbeats 6000000
set_option maxRecDepth 16384
noncomputable def base : List Nat := [13568,17280,33120,43520,52224,61440]

noncomputable def page0 : List Op := [
  .pay ⟨60,[0,0,0,0,0,7,7,10,20,10,10,10,20,20,20,27],13,47,[]⟩
]
noncomputable def out0 : List Frame := []
theorem check0 : run base page0 [initial] = some out0 := by decide +kernel

noncomputable def pages : List (List Op) := [page0]
theorem certified : Certified base pages :=
  ⟨by decide +kernel, .more check0 (.nil)⟩
end Heavy.AllLow.R_935
namespace Heavy.AllLow.R_936
set_option maxHeartbeats 6000000
set_option maxRecDepth 16384
noncomputable def base : List Nat := [13568,18048,35200,36352,49472,61440]

noncomputable def page0 : List Op := [
  .pay ⟨44,[0,0,0,0,0,0,0,11,11,12,12,12,11,11,11,22],10,34,[]⟩
]
noncomputable def out0 : List Frame := []
theorem check0 : run base page0 [initial] = some out0 := by decide +kernel

noncomputable def pages : List (List Op) := [page0]
theorem certified : Certified base pages :=
  ⟨by decide +kernel, .more check0 (.nil)⟩
end Heavy.AllLow.R_936
namespace Heavy.AllLow.R_937
set_option maxHeartbeats 6000000
set_option maxRecDepth 16384
noncomputable def base : List Nat := [13824,16992,24960,35584,52224,61440]

noncomputable def page0 : List Op := [
  .pay ⟨62,[0,0,0,0,0,7,7,7,7,24,17,17,17,24,24,17],14,48,[]⟩
]
noncomputable def out0 : List Frame := []
theorem check0 : run base page0 [initial] = some out0 := by decide +kernel

noncomputable def pages : List (List Op) := [page0]
theorem certified : Certified base pages :=
  ⟨by decide +kernel, .more check0 (.nil)⟩
end Heavy.AllLow.R_937
namespace Heavy.AllLow.R_938
set_option maxHeartbeats 6000000
set_option maxRecDepth 16384
noncomputable def base : List Nat := [13824,17056,35584,41152,52224,61440]

noncomputable def page0 : List Op := [
  .pay ⟨178,[0,0,0,0,0,21,14,35,21,61,40,61,40,54,61,75],42,136,[]⟩
]
noncomputable def out0 : List Frame := []
theorem check0 : run base page0 [initial] = some out0 := by decide +kernel

noncomputable def pages : List (List Op) := [page0]
theorem certified : Certified base pages :=
  ⟨by decide +kernel, .more check0 (.nil)⟩
end Heavy.AllLow.R_938
namespace Heavy.AllLow.R_939
set_option maxHeartbeats 6000000
set_option maxRecDepth 16384
noncomputable def base : List Nat := [14352,19584,34912,36352,57600,61440]

noncomputable def page0 : List Op := [
  .pay ⟨24,[0,0,0,0,5,3,3,5,0,2,7,10,8,8,8,8],6,18,[]⟩
]
noncomputable def out0 : List Frame := []
theorem check0 : run base page0 [initial] = some out0 := by decide +kernel

noncomputable def pages : List (List Op) := [page0]
theorem certified : Certified base pages :=
  ⟨by decide +kernel, .more check0 (.nil)⟩
end Heavy.AllLow.R_939
namespace Heavy.AllLow.R_940
set_option maxHeartbeats 6000000
set_option maxRecDepth 16384
noncomputable def base : List Nat := [14400,17504,36352,42112,51456,61440]

noncomputable def page0 : List Op := [
  .pay ⟨92,[0,0,0,0,0,12,25,3,25,3,18,28,25,28,37,43],24,68,[]⟩
]
noncomputable def out0 : List Frame := []
theorem check0 : run base page0 [initial] = some out0 := by decide +kernel

noncomputable def pages : List (List Op) := [page0]
theorem certified : Certified base pages :=
  ⟨by decide +kernel, .more check0 (.nil)⟩
end Heavy.AllLow.R_940
namespace Heavy.AllLow.R_941
set_option maxHeartbeats 6000000
set_option maxRecDepth 16384
noncomputable def base : List Nat := [14400,19072,19712,36352,41344,61440]

noncomputable def page0 : List Op := [
  .pay ⟨27,[0,0,0,0,0,0,0,5,5,5,5,10,10,10,10,10],7,20,[]⟩
]
noncomputable def out0 : List Frame := []
theorem check0 : run base page0 [initial] = some out0 := by decide +kernel

noncomputable def pages : List (List Op) := [page0]
theorem certified : Certified base pages :=
  ⟨by decide +kernel, .more check0 (.nil)⟩
end Heavy.AllLow.R_941
namespace Heavy.AllLow.R_942
set_option maxHeartbeats 6000000
set_option maxRecDepth 16384
noncomputable def base : List Nat := [14400,19072,19712,36352,49248,61440]

noncomputable def page0 : List Op := [
  .pay ⟨96,[0,0,0,0,0,17,17,14,14,28,28,45,17,17,31,31],20,76,[]⟩
]
noncomputable def out0 : List Frame := []
theorem check0 : run base page0 [initial] = some out0 := by decide +kernel

noncomputable def pages : List (List Op) := [page0]
theorem certified : Certified base pages :=
  ⟨by decide +kernel, .more check0 (.nil)⟩
end Heavy.AllLow.R_942
namespace Heavy.AllLow.R_943
set_option maxHeartbeats 6000000
set_option maxRecDepth 16384
noncomputable def base : List Nat := [14400,19584,33472,36352,57600,61440]

noncomputable def page0 : List Op := [
  .pay ⟨44,[0,0,0,0,0,0,11,11,0,12,12,12,11,11,11,22],10,34,[]⟩
]
noncomputable def out0 : List Frame := []
theorem check0 : run base page0 [initial] = some out0 := by decide +kernel

noncomputable def pages : List (List Op) := [page0]
theorem certified : Certified base pages :=
  ⟨by decide +kernel, .more check0 (.nil)⟩
end Heavy.AllLow.R_943
namespace Heavy.AllLow.R_944
set_option maxHeartbeats 6000000
set_option maxRecDepth 16384
noncomputable def base : List Nat := [14400,32880,36352,42112,51456,61440]

noncomputable def page0 : List Op := [
  .pay ⟨63,[0,0,0,0,7,7,20,3,13,6,9,19,19,22,19,29],15,48,[]⟩
]
noncomputable def out0 : List Frame := []
theorem check0 : run base page0 [initial] = some out0 := by decide +kernel

noncomputable def pages : List (List Op) := [page0]
theorem certified : Certified base pages :=
  ⟨by decide +kernel, .more check0 (.nil)⟩
end Heavy.AllLow.R_944
namespace Heavy.AllLow.R_945
set_option maxHeartbeats 6000000
set_option maxRecDepth 16384
noncomputable def base : List Nat := [14464,16800,25152,35584,52224,61440]

noncomputable def page0 : List Op := [
  .pay ⟨26,[0,0,0,0,0,4,3,6,4,3,8,8,5,8,12,11],6,20,[]⟩
]
noncomputable def out0 : List Frame := []
theorem check0 : run base page0 [initial] = some out0 := by decide +kernel

noncomputable def pages : List (List Op) := [page0]
theorem certified : Certified base pages :=
  ⟨by decide +kernel, .more check0 (.nil)⟩
end Heavy.AllLow.R_945
namespace Heavy.AllLow.R_946
set_option maxHeartbeats 6000000
set_option maxRecDepth 16384
noncomputable def base : List Nat := [14464,17088,35584,41056,52224,61440]

noncomputable def page0 : List Op := [
  .pay ⟨140,[0,0,0,0,0,6,24,37,6,24,37,43,37,43,55,67],36,104,[]⟩
]
noncomputable def out0 : List Frame := []
theorem check0 : run base page0 [initial] = some out0 := by decide +kernel

noncomputable def pages : List (List Op) := [page0]
theorem certified : Certified base pages :=
  ⟨by decide +kernel, .more check0 (.nil)⟩
end Heavy.AllLow.R_946
namespace Heavy.AllLow.R_947
set_option maxHeartbeats 6000000
set_option maxRecDepth 16384
noncomputable def base : List Nat := [14464,18048,32992,36352,51456,61440]

noncomputable def page0 : List Op := [
  .pay ⟨30,[0,0,0,0,0,4,4,10,10,5,5,10,5,5,10,14],6,24,[]⟩
]
noncomputable def out0 : List Frame := []
theorem check0 : run base page0 [initial] = some out0 := by decide +kernel

noncomputable def pages : List (List Op) := [page0]
theorem certified : Certified base pages :=
  ⟨by decide +kernel, .more check0 (.nil)⟩
end Heavy.AllLow.R_947
namespace Heavy.AllLow.R_948
set_option maxHeartbeats 6000000
set_option maxRecDepth 16384
noncomputable def base : List Nat := [14464,19712,25152,33216,36352,61440]

noncomputable def page0 : List Op := [
  .pay ⟨18,[0,0,0,0,0,0,5,5,5,5,5,5,5,5,5,5],3,15,[]⟩
]
noncomputable def out0 : List Frame := []
theorem check0 : run base page0 [initial] = some out0 := by decide +kernel

noncomputable def pages : List (List Op) := [page0]
theorem certified : Certified base pages :=
  ⟨by decide +kernel, .more check0 (.nil)⟩
end Heavy.AllLow.R_948
namespace Heavy.AllLow.R_949
set_option maxHeartbeats 6000000
set_option maxRecDepth 16384
noncomputable def base : List Nat := [14464,19712,33952,36352,41280,61440]

noncomputable def page0 : List Op := [
  .pay ⟨17,[0,0,0,0,0,2,2,3,3,5,8,6,3,5,3,7],4,13,[]⟩
]
noncomputable def out0 : List Frame := []
theorem check0 : run base page0 [initial] = some out0 := by decide +kernel

noncomputable def pages : List (List Op) := [page0]
theorem certified : Certified base pages :=
  ⟨by decide +kernel, .more check0 (.nil)⟩
end Heavy.AllLow.R_949
namespace Heavy.AllLow.R_950
set_option maxHeartbeats 6000000
set_option maxRecDepth 16384
noncomputable def base : List Nat := [14464,19712,34864,36352,41280,61440]

noncomputable def page0 : List Op := [
  .pay ⟨44,[0,0,0,0,4,4,9,1,10,9,10,14,10,19,10,22],11,33,[]⟩
]
noncomputable def out0 : List Frame := []
theorem check0 : run base page0 [initial] = some out0 := by decide +kernel

noncomputable def pages : List (List Op) := [page0]
theorem certified : Certified base pages :=
  ⟨by decide +kernel, .more check0 (.nil)⟩
end Heavy.AllLow.R_950
namespace Heavy.AllLow.R_951
set_option maxHeartbeats 6000000
set_option maxRecDepth 16384
noncomputable def base : List Nat := [14464,19712,34864,36352,49344,61440]

noncomputable def page0 : List Op := [
  .pay ⟨170,[0,0,0,0,18,18,43,43,24,6,30,67,43,43,67,67],36,134,[]⟩
]
noncomputable def out0 : List Frame := []
theorem check0 : run base page0 [initial] = some out0 := by decide +kernel

noncomputable def pages : List (List Op) := [page0]
theorem certified : Certified base pages :=
  ⟨by decide +kernel, .more check0 (.nil)⟩
end Heavy.AllLow.R_951
namespace Heavy.AllLow.R_952
set_option maxHeartbeats 6000000
set_option maxRecDepth 16384
noncomputable def base : List Nat := [14464,25152,32992,35584,52224,61440]

noncomputable def page0 : List Op := [
  .pay ⟨92,[0,0,0,0,0,18,18,19,18,18,1,19,35,35,35,37],20,72,[]⟩
]
noncomputable def out0 : List Frame := []
theorem check0 : run base page0 [initial] = some out0 := by decide +kernel

noncomputable def pages : List (List Op) := [page0]
theorem certified : Certified base pages :=
  ⟨by decide +kernel, .more check0 (.nil)⟩
end Heavy.AllLow.R_952
namespace Heavy.AllLow.R_953
set_option maxHeartbeats 6000000
set_option maxRecDepth 16384
noncomputable def base : List Nat := [14464,32920,35584,41056,52224,61440]

noncomputable def page0 : List Op := [
  .pay ⟨79,[0,0,0,9,9,6,6,23,9,9,14,23,23,29,23,38],18,61,[]⟩
]
noncomputable def out0 : List Frame := []
theorem check0 : run base page0 [initial] = some out0 := by decide +kernel

noncomputable def pages : List (List Op) := [page0]
theorem certified : Certified base pages :=
  ⟨by decide +kernel, .more check0 (.nil)⟩
end Heavy.AllLow.R_953
namespace Heavy.AllLow.R_954
set_option maxHeartbeats 6000000
set_option maxRecDepth 16384
noncomputable def base : List Nat := [14464,33472,34864,41728,52224,61440]

noncomputable def page0 : List Op := [
  .pay ⟨376,[0,0,0,0,42,42,36,113,18,54,77,119,113,131,113,173],90,286,[]⟩
]
noncomputable def out0 : List Frame := []
theorem check0 : run base page0 [initial] = some out0 := by decide +kernel

noncomputable def pages : List (List Op) := [page0]
theorem certified : Certified base pages :=
  ⟨by decide +kernel, .more check0 (.nil)⟩
end Heavy.AllLow.R_954
namespace Heavy.AllLow.R_955
set_option maxHeartbeats 6000000
set_option maxRecDepth 16384
noncomputable def base : List Nat := [14592,16688,33216,51712,52224,61440]

noncomputable def page0 : List Op := [
  .pay ⟨62,[0,0,0,0,7,7,7,7,24,0,17,17,17,17,24,24],14,48,[]⟩
]
noncomputable def out0 : List Frame := []
theorem check0 : run base page0 [initial] = some out0 := by decide +kernel

noncomputable def pages : List (List Op) := [page0]
theorem certified : Certified base pages :=
  ⟨by decide +kernel, .more check0 (.nil)⟩
end Heavy.AllLow.R_955
namespace Heavy.AllLow.R_956
set_option maxHeartbeats 6000000
set_option maxRecDepth 16384
noncomputable def base : List Nat := [16422,32824,49344,49920,52224,61440]

noncomputable def page0 : List Op := [
  .pay ⟨30,[3,5,5,5,5,10,5,5,5,5,5,5,5,5,12,12],0,25,[]⟩
]
noncomputable def out0 : List Frame := []
theorem check0 : run base page0 [initial] = some out0 := by decide +kernel

noncomputable def pages : List (List Op) := [page0]
theorem certified : Certified base pages :=
  ⟨by decide +kernel, .more check0 (.nil)⟩
end Heavy.AllLow.R_956
namespace Heavy.AllLow.R_957
set_option maxHeartbeats 6000000
set_option maxRecDepth 16384
noncomputable def base : List Nat := [16428,16592,32992,49920,52224,61440]

noncomputable def page0 : List Op := [
  .pay ⟨97,[0,0,20,20,30,20,30,30,10,10,10,10,10,10,50,30],17,80,[16419]⟩
]
noncomputable def out0 : List Frame := []
theorem check0 : run base page0 [initial] = some out0 := by decide +kernel

noncomputable def pages : List (List Op) := [page0]
theorem certified : Certified base pages :=
  ⟨by decide +kernel, .more check0 (.nil)⟩
end Heavy.AllLow.R_957
namespace Heavy.AllLow.R_958
set_option maxHeartbeats 6000000
set_option maxRecDepth 16384
noncomputable def base : List Nat := [16440,32976,32992,49920,52224,61440]

noncomputable def page0 : List Op := [
  .pay ⟨118,[0,0,0,35,35,35,35,35,6,6,6,6,6,6,53,53],30,88,[]⟩
]
noncomputable def out0 : List Frame := []
theorem check0 : run base page0 [initial] = some out0 := by decide +kernel

noncomputable def pages : List (List Op) := [page0]
theorem certified : Certified base pages :=
  ⟨by decide +kernel, .more check0 (.nil)⟩
end Heavy.AllLow.R_958
namespace Heavy.AllLow.R_959
set_option maxHeartbeats 6000000
set_option maxRecDepth 16384
noncomputable def base : List Nat := [16454,16536,32992,49920,52224,61440]

noncomputable def page0 : List Op := [
  .pay ⟨18,[2,3,3,3,3,3,6,6,3,3,3,3,3,3,7,7],0,15,[]⟩
]
noncomputable def out0 : List Frame := []
theorem check0 : run base page0 [initial] = some out0 := by decide +kernel

noncomputable def pages : List (List Op) := [page0]
theorem certified : Certified base pages :=
  ⟨by decide +kernel, .more check0 (.nil)⟩
end Heavy.AllLow.R_959
namespace Heavy.AllLow.R_960
set_option maxHeartbeats 6000000
set_option maxRecDepth 16384
noncomputable def base : List Nat := [16460,16560,41152,49920,52224,61440]

noncomputable def page0 : List Op := [
  .pay ⟨121,[0,0,19,19,19,19,19,19,13,13,13,13,32,32,64,58],25,96,[16451,16515]⟩
]
noncomputable def out0 : List Frame := []
theorem check0 : run base page0 [initial] = some out0 := by decide +kernel

noncomputable def pages : List (List Op) := [page0]
theorem certified : Certified base pages :=
  ⟨by decide +kernel, .more check0 (.nil)⟩
end Heavy.AllLow.R_960
namespace Heavy.AllLow.R_961
set_option maxHeartbeats 6000000
set_option maxRecDepth 16384
noncomputable def base : List Nat := [16468,32920,32992,49920,52224,61440]

noncomputable def page0 : List Op := [
  .enter 16515,
  .pay ⟨104,[15,15,20,15,20,15,20,30,15,15,15,15,24,24,44,39],0,89,[]⟩,
  .pay ⟨59,[0,0,10,10,10,10,10,10,10,10,10,10,10,10,30,30],9,50,[32775,32787,32835]⟩
]
noncomputable def out0 : List Frame := []
theorem check0 : run base page0 [initial] = some out0 := by decide +kernel

noncomputable def pages : List (List Op) := [page0]
theorem certified : Certified base pages :=
  ⟨by decide +kernel, .more check0 (.nil)⟩
end Heavy.AllLow.R_961
namespace Heavy.AllLow.R_962
set_option maxHeartbeats 6000000
set_option maxRecDepth 16384
noncomputable def base : List Nat := [16472,16800,33216,50688,59392,61440]

noncomputable def page0 : List Op := [
  .pay ⟨57,[0,0,0,13,13,13,13,13,13,4,4,0,14,14,31,18],13,44,[]⟩
]
noncomputable def out0 : List Frame := []
theorem check0 : run base page0 [initial] = some out0 := by decide +kernel

noncomputable def pages : List (List Op) := [page0]
theorem certified : Certified base pages :=
  ⟨by decide +kernel, .more check0 (.nil)⟩
end Heavy.AllLow.R_962
namespace Heavy.AllLow.R_963
set_option maxHeartbeats 6000000
set_option maxRecDepth 16384
noncomputable def base : List Nat := [16472,24736,35008,49920,52224,61440]

noncomputable def page0 : List Op := [
  .pay ⟨7,[0,0,0,1,1,1,1,1,0,0,2,2,1,2,4,3],2,5,[]⟩
]
noncomputable def out0 : List Frame := []
theorem check0 : run base page0 [initial] = some out0 := by decide +kernel

noncomputable def pages : List (List Op) := [page0]
theorem certified : Certified base pages :=
  ⟨by decide +kernel, .more check0 (.nil)⟩
end Heavy.AllLow.R_963
namespace Heavy.AllLow.R_964
set_option maxHeartbeats 6000000
set_option maxRecDepth 16384
noncomputable def base : List Nat := [16488,32944,41152,49920,52224,61440]

noncomputable def page0 : List Op := [
  .bundle [32779,16515] 32779 ⟨38,[5,5,0,10,5,10,10,10,5,5,5,5,5,10,15,15],3,30,[]⟩,
  .image [0,2,1,3,4,5,6,7,8,9,10,11,12,13,14,15] [16515,32779],
  .image [1,0,2,3,4,5,6,7,8,9,10,11,12,13,14,15] [16517,32781],
  .bundle [10528,9504,10784,9760] 10528 ⟨419,[0,0,0,53,66,119,62,75,66,66,66,66,66,75,185,207],93,326,[]⟩,
  .enter 17026,
  .pay ⟨23,[0,2,0,4,2,6,4,4,2,4,2,2,5,5,11,11],6,17,[]⟩,
  .image [0,1,2,3,4,5,6,7,9,8,10,11,12,13,14,15] [17026],
  .image [1,0,2,3,4,5,6,7,8,9,10,11,12,13,14,15] [16770,17026],
  .image [0,1,2,3,4,5,6,7,10,11,8,9,12,13,14,15] [16769,16770,17025,17026],
  .image [0,2,1,3,4,5,6,7,8,9,10,11,12,13,14,15] [16770,17026,17538,18562],
  .bundle [32803,32805] 32803 ⟨87,[13,13,13,13,13,26,15,15,13,13,13,13,20,22,33,35],0,74,[]⟩,
  .enter 33034,
  .pay ⟨53,[0,6,0,10,6,10,10,12,12,6,6,6,7,13,23,25],12,41,[32837]⟩,
  .image [0,1,2,3,4,5,6,7,9,8,10,11,12,13,14,15] [33034],
  .image [0,1,2,3,4,5,6,7,10,11,8,9,12,13,14,15] [33034,33290],
  .image [1,0,2,3,4,5,6,7,8,9,10,11,12,13,14,15] [33034,33290,33802,34826],
  .image [0,2,1,3,4,5,6,7,8,9,10,11,12,13,14,15] [33034,33290,33802,34826],
  .pay ⟨68,[0,0,0,8,6,14,14,12,3,3,3,3,18,24,32,36],24,50,[]⟩
]
noncomputable def out0 : List Frame := []
theorem check0 : run base page0 [initial] = some out0 := by decide +kernel

noncomputable def pages : List (List Op) := [page0]
theorem certified : Certified base pages :=
  ⟨by decide +kernel, .more check0 (.nil)⟩
end Heavy.AllLow.R_964
namespace Heavy.AllLow.R_965
set_option maxHeartbeats 6000000
set_option maxRecDepth 16384
noncomputable def base : List Nat := [16496,33184,33216,50688,59392,61440]

noncomputable def page0 : List Op := [
  .pay ⟨302,[0,0,0,0,91,91,91,91,91,18,18,12,12,24,133,133],78,224,[]⟩
]
noncomputable def out0 : List Frame := []
theorem check0 : run base page0 [initial] = some out0 := by decide +kernel

noncomputable def pages : List (List Op) := [page0]
theorem certified : Certified base pages :=
  ⟨by decide +kernel, .more check0 (.nil)⟩
end Heavy.AllLow.R_965
namespace Heavy.AllLow.R_966
set_option maxHeartbeats 6000000
set_option maxRecDepth 16384
noncomputable def base : List Nat := [16518,16664,16992,33664,52224,61440]

noncomputable def page0 : List Op := [
  .bundle [16643,16645,16646,16899,17153,16901,16902] 16643 ⟨48,[5,11,11,8,8,8,8,11,13,13,8,8,8,8,19,16],0,43,[]⟩,
  .image [0,3,4,1,2,5,6,8,7,9,10,11,12,13,14,15] [16643,16645,16899,16901,17153],
  .image [0,1,2,5,6,3,4,7,9,8,10,11,12,13,14,15] [16521,16529,16905,16913,17025],
  .enter 16515,
  .pay ⟨208,[26,52,26,41,41,41,41,52,41,41,37,37,37,37,85,74],0,189,[]⟩,
  .image [0,2,1,3,4,5,6,7,8,9,10,11,12,13,14,15] [16515],
  .image [0,3,4,1,2,5,6,8,7,9,10,11,12,13,14,15] [16515,16517],
  .image [0,1,2,5,6,3,4,7,9,8,10,11,12,13,14,15] [16649,16657],
  .enter 18561,
  .pay ⟨226,[33,33,33,44,44,44,44,66,44,44,36,69,36,36,94,72],0,207,[]⟩,
  .image [0,1,2,3,4,5,6,7,8,9,11,10,12,13,14,15] [18561],
  .image [0,1,2,3,4,5,6,7,8,9,12,13,10,11,14,15] [17537,18561],
  .image [0,3,4,1,2,5,6,8,7,9,10,11,12,13,14,15] [17537,18561,20609,24705],
  .image [0,1,2,5,6,3,4,7,9,8,10,11,12,13,14,15] [17665,18689,20737,24833],
  .pay ⟨152,[0,30,30,30,30,30,30,32,32,32,27,27,27,27,60,56],6,143,[]⟩
]
noncomputable def out0 : List Frame := []
theorem check0 : run base page0 [initial] = some out0 := by decide +kernel

noncomputable def pages : List (List Op) := [page0]
theorem certified : Certified base pages :=
  ⟨by decide +kernel, .more check0 (.nil)⟩
end Heavy.AllLow.R_966
namespace Heavy.AllLow.R_967
set_option maxHeartbeats 6000000
set_option maxRecDepth 16384
noncomputable def base : List Nat := [16518,32920,32992,49920,52224,61440]

noncomputable def page0 : List Op := [
  .pay ⟨34,[5,5,5,5,5,5,5,10,5,5,5,5,9,9,14,14],0,29,[]⟩
]
noncomputable def out0 : List Frame := []
theorem check0 : run base page0 [initial] = some out0 := by decide +kernel

noncomputable def pages : List (List Op) := [page0]
theorem certified : Certified base pages :=
  ⟨by decide +kernel, .more check0 (.nil)⟩
end Heavy.AllLow.R_967
namespace Heavy.AllLow.R_968
set_option maxHeartbeats 6000000
set_option maxRecDepth 16384
noncomputable def base : List Nat := [16524,16688,33216,50688,59392,61440]

noncomputable def page0 : List Op := [
  .enter 17474,
  .bundle [16451,16961] 16451 ⟨101,[15,15,18,18,18,18,20,23,23,15,15,15,15,30,42,35],0,86,[]⟩,
  .pay ⟨162,[0,20,27,27,27,27,27,34,34,20,40,20,20,40,74,67],21,128,[18497,20545]⟩,
  .image [0,1,2,3,4,5,6,7,8,10,9,11,12,13,14,15] [17474],
  .image [1,0,2,3,4,5,6,7,8,9,10,11,12,13,14,15] [16962,17474],
  .bundle [32930,32914,16578] 32930 ⟨45,[0,6,6,6,8,8,6,12,8,6,6,6,7,13,21,19],6,33,[]⟩,
  .image [0,1,4,5,2,3,6,8,7,9,10,11,12,13,14,15] [16578,32914],
  .image [1,0,2,3,4,5,6,7,8,9,10,11,12,13,14,15] [16706,32930,33030],
  .enter 9480,
  .enter 16458,
  .pay ⟨61,[3,9,9,15,10,10,12,12,16,9,9,9,9,18,25,21],3,49,[]⟩,
  .image [1,0,2,3,4,5,6,7,8,9,10,11,12,13,14,15] [16458],
  .bundle [8848,8864] 8848 ⟨157,[0,0,25,25,25,25,11,36,36,21,21,0,42,42,71,74],33,124,[]⟩,
  .enter 16643,
  .pay ⟨75,[9,9,12,12,9,9,9,21,27,11,11,9,9,18,30,29],7,59,[]⟩,
  .bundle [24641,24642] 24641 ⟨176,[24,24,33,33,33,33,32,41,41,27,27,24,27,51,69,62],0,152,[]⟩,
  .enter 8964,
  .pay ⟨74,[6,6,15,15,12,12,11,17,23,15,15,9,9,21,27,23],3,65,[]⟩,
  .enter 32793,
  .pay ⟨69,[7,0,8,15,15,8,8,16,16,14,14,7,7,14,30,29],10,59,[32810]⟩,
  .image [0,1,2,3,5,4,6,7,8,9,10,11,12,13,14,15] [32793],
  .image [1,0,2,3,4,5,6,7,8,9,10,11,12,13,14,15] [32793,32809],
  .enter 9376,
  .pay ⟨482,[0,0,59,110,75,78,54,113,129,66,120,33,33,120,200,186],108,407,[]⟩,
  .image [0,1,2,3,5,4,6,7,8,9,10,11,12,13,14,15] [9376],
  .enter 9476,
  .pay ⟨70,[0,0,14,14,8,8,7,21,22,10,17,2,8,17,32,20],14,56,[]⟩,
  .pay ⟨949,[0,0,123,147,131,131,90,213,221,147,147,106,106,212,466,425],246,793,[8968]⟩,
  .image [0,1,3,2,4,5,6,7,8,9,10,11,12,13,14,15] [9480],
  .image [0,1,2,3,4,5,6,7,8,10,9,11,12,13,14,15] [9476,9480],
  .image [0,1,4,5,2,3,6,8,7,9,10,11,12,13,14,15] [8964,8968,9476,9480],
  .enter 16458,
  .pay ⟨29,[0,5,5,6,4,4,5,5,8,4,4,4,4,8,13,12],3,22,[]⟩,
  .image [0,1,3,2,4,5,6,7,8,9,10,11,12,13,14,15] [16458],
  .image [1,0,2,3,4,5,6,7,8,9,10,11,12,13,14,15] [16454,16458],
  .image [0,1,4,5,2,3,6,8,7,9,10,11,12,13,14,15] [16453,16454,16457,16458],
  .enter 16451,
  .pay ⟨22,[3,3,4,4,4,4,4,5,5,3,3,3,4,7,9,8],0,19,[]⟩,
  .enter 16515,
  .pay ⟨188,[24,24,24,24,29,29,24,72,53,24,24,24,24,48,77,72],15,149,[]⟩,
  .image [0,1,4,5,2,3,6,8,7,9,10,11,12,13,14,15] [16515],
  .enter 32794,
  .bundle [32805,32868,32806] 32805 ⟨158,[21,21,29,29,29,29,28,36,36,24,24,24,24,48,64,58],0,137,[]⟩,
  .enter 32789,
  .pay ⟨209,[27,27,32,32,54,27,27,59,54,27,27,27,27,54,86,81],15,167,[]⟩,
  .image [0,1,5,4,3,2,6,8,7,9,10,11,12,13,14,15] [32789],
  .enter 20546,
  .pay ⟨186,[0,38,36,39,39,36,38,39,39,32,32,32,38,35,72,70],6,150,[]⟩,
  .image [0,1,2,3,4,5,6,7,8,9,10,12,11,13,14,15] [20546],
  .pay ⟨362,[0,21,44,65,65,44,37,81,81,42,42,42,42,84,172,163],90,293,[]⟩,
  .image [0,1,3,2,4,5,6,7,8,9,10,11,12,13,14,15] [32794],
  .image [0,1,2,3,5,4,6,7,8,9,10,11,12,13,14,15] [32790,32794],
  .image [1,0,2,3,4,5,6,7,8,9,10,11,12,13,14,15] [32790,32794,32806,32810],
  .bundle [18498,20546] 18498 ⟨5,[0,1,1,1,1,1,1,1,1,1,1,1,1,1,2,2],0,4,[]⟩,
  .image [1,0,2,3,4,5,6,7,8,9,10,11,12,13,14,15] [18498,20546],
  .pay ⟨439,[0,0,59,59,59,59,42,101,101,51,51,51,51,102,220,195],126,355,[]⟩
]
noncomputable def out0 : List Frame := []
theorem check0 : run base page0 [initial] = some out0 := by decide +kernel

noncomputable def pages : List (List Op) := [page0]
theorem certified : Certified base pages :=
  ⟨by decide +kernel, .more check0 (.nil)⟩
end Heavy.AllLow.R_968
namespace Heavy.AllLow.R_969
set_option maxHeartbeats 6000000
set_option maxRecDepth 16384
noncomputable def base : List Nat := [16524,32944,41152,49920,52224,61440]

noncomputable def page0 : List Op := [
  .pay ⟨19,[3,3,3,3,3,3,3,6,3,3,3,3,4,7,7,7],0,16,[]⟩
]
noncomputable def out0 : List Frame := []
theorem check0 : run base page0 [initial] = some out0 := by decide +kernel

noncomputable def pages : List (List Op) := [page0]
theorem certified : Certified base pages :=
  ⟨by decide +kernel, .more check0 (.nil)⟩
end Heavy.AllLow.R_969
namespace Heavy.AllLow.R_970
set_option maxHeartbeats 6000000
set_option maxRecDepth 16384
noncomputable def base : List Nat := [16524,32976,32992,49920,52224,61440]

noncomputable def page0 : List Op := [
  .pay ⟨32,[5,5,5,5,5,5,10,10,5,5,5,5,7,7,12,12],0,27,[]⟩
]
noncomputable def out0 : List Frame := []
theorem check0 : run base page0 [initial] = some out0 := by decide +kernel

noncomputable def pages : List (List Op) := [page0]
theorem certified : Certified base pages :=
  ⟨by decide +kernel, .more check0 (.nil)⟩
end Heavy.AllLow.R_970
namespace Heavy.AllLow.R_971
set_option maxHeartbeats 6000000
set_option maxRecDepth 16384
noncomputable def base : List Nat := [16536,16736,41344,51712,52224,61440]

noncomputable def page0 : List Op := [
  .pay ⟨43,[0,0,0,6,6,6,6,6,6,0,0,0,19,19,25,19],12,31,[]⟩
]
noncomputable def out0 : List Frame := []
theorem check0 : run base page0 [initial] = some out0 := by decide +kernel

noncomputable def pages : List (List Op) := [page0]
theorem certified : Certified base pages :=
  ⟨by decide +kernel, .more check0 (.nil)⟩
end Heavy.AllLow.R_971
namespace Heavy.AllLow.R_972
set_option maxHeartbeats 6000000
set_option maxRecDepth 16384
noncomputable def base : List Nat := [16552,33072,33216,50688,59392,61440]

noncomputable def page0 : List Op := [
  .enter 32782,
  .pay ⟨183,[0,26,26,45,30,30,30,30,41,26,26,26,26,52,78,82],19,138,[]⟩,
  .image [1,0,2,3,4,5,6,7,8,9,10,11,12,13,14,15] [32782],
  .image [0,2,1,3,4,5,6,7,8,9,10,11,12,13,14,15] [32781],
  .bundle [16646,16650,16652] 16646 ⟨199,[0,27,27,37,30,37,30,37,57,27,27,27,27,54,88,84],24,148,[]⟩,
  .image [1,0,2,3,4,5,6,7,8,9,10,11,12,13,14,15] [16646,16650],
  .image [0,2,1,3,4,5,6,7,8,9,10,11,12,13,14,15] [16645],
  .enter 32806,
  .pay ⟨424,[0,57,57,57,57,114,76,76,76,59,59,59,59,118,177,196],57,312,[32793]⟩,
  .image [1,0,2,3,4,5,6,7,8,9,10,11,12,13,14,15] [32806],
  .image [0,1,2,3,6,7,4,5,8,9,10,11,12,13,14,15] [32805,32806],
  .image [0,2,1,3,4,5,6,7,8,9,10,11,12,13,14,15] [32805,32901],
  .bundle [8800,9312] 8800 ⟨170,[0,0,0,29,54,56,27,29,54,27,27,6,21,27,56,81],33,137,[]⟩,
  .image [0,1,2,3,6,7,4,5,8,9,10,11,12,13,14,15] [8800,9312],
  .enter 16482,
  .pay ⟨447,[0,57,0,57,50,107,76,76,76,50,50,50,50,100,207,219],114,333,[]⟩,
  .image [1,0,2,3,4,5,6,7,8,9,10,11,12,13,14,15] [16482],
  .image [0,1,2,3,6,7,4,5,8,9,10,11,12,13,14,15] [16481,16482],
  .image [0,2,1,3,4,5,6,7,8,9,10,11,12,13,14,15] [16482,16530],
  .bundle [16976,17488,18176] 16976 ⟨55,[0,0,0,7,9,10,9,10,12,9,9,0,12,12,28,24],15,40,[]⟩,
  .enter 33802,
  .pay ⟨26,[0,3,0,5,3,5,3,5,6,3,6,3,3,6,11,12],6,20,[]⟩,
  .image [0,1,2,3,4,5,6,7,8,10,9,11,12,13,14,15] [33802],
  .image [1,0,2,3,4,5,6,7,8,9,10,11,12,13,14,15] [33290,33802],
  .image [0,2,1,3,4,5,6,7,8,9,10,11,12,13,14,15] [33290,33802],
  .bundle [16706,32842] 16706 ⟨238,[0,26,0,52,27,53,52,52,53,26,26,26,26,52,104,105],55,183,[]⟩,
  .image [0,1,2,3,6,7,4,5,8,9,10,11,12,13,14,15] [16706,32842],
  .image [1,0,2,3,4,5,6,7,8,9,10,11,12,13,14,15] [16658,16706,32794,32842],
  .image [0,2,1,3,4,5,6,7,8,9,10,11,12,13,14,15] [16658,16706,32794,32842],
  .enter 16465,
  .enter 17153,
  .pay ⟨446,[78,0,0,68,78,83,78,83,93,111,33,33,33,66,212,192],108,338,[]⟩,
  .image [0,1,2,3,4,5,6,7,8,10,9,11,12,13,14,15] [17153],
  .enter 17154,
  .pay ⟨170,[21,21,0,29,27,35,27,35,33,42,21,21,21,42,71,75],24,125,[]⟩,
  .image [0,1,2,3,4,5,6,7,8,10,9,11,12,13,14,15] [17154],
  .image [0,2,1,3,4,5,6,7,8,9,10,11,12,13,14,15] [17154,17666],
  .bundle [16466,16468] 16466 ⟨517,[63,63,63,91,126,112,126,112,84,63,63,87,87,111,202,195],42,436,[]⟩,
  .pay ⟨275,[13,0,0,30,29,59,29,59,45,13,13,42,42,84,127,142],90,214,[]⟩,
  .image [1,0,2,3,4,5,6,7,8,9,10,11,12,13,14,15] [16465],
  .image [0,2,1,3,4,5,6,7,8,9,10,11,12,13,14,15] [16466],
  .bundle [8992,9504] 8992 ⟨124,[0,0,0,11,23,34,11,22,34,23,23,0,23,23,57,57],33,91,[]⟩,
  .image [0,1,2,3,6,7,4,5,8,9,10,11,12,13,14,15] [8992,9504],
  .enter 17154,
  .pay ⟨842,[0,57,0,152,114,152,114,152,171,154,97,97,97,194,386,405],228,654,[8864,9480]⟩,
  .image [0,1,2,3,4,5,6,7,8,10,9,11,12,13,14,15] [17154],
  .image [1,0,2,3,4,5,6,7,8,9,10,11,12,13,14,15] [17154,17666],
  .image [0,2,1,3,4,5,6,7,8,9,10,11,12,13,14,15] [17154,17666],
  .enter 8968,
  .enter 9480,
  .pay ⟨210,[20,20,20,63,24,40,24,40,71,47,47,20,20,67,67,75],12,178,[]⟩,
  .pay ⟨790,[17,17,17,107,76,166,76,166,152,76,59,118,118,236,351,396],236,638,[9376,16472]⟩,
  .image [0,1,2,3,4,5,6,7,8,10,9,11,12,13,14,15] [8968],
  .pay ⟨1042,[0,0,0,124,93,217,93,217,186,72,72,144,144,288,484,546],372,814,[8864,9376,16472]⟩
]
noncomputable def out0 : List Frame := []
theorem check0 : run base page0 [initial] = some out0 := by decide +kernel

noncomputable def pages : List (List Op) := [page0]
theorem certified : Certified base pages :=
  ⟨by decide +kernel, .more check0 (.nil)⟩
end Heavy.AllLow.R_972
namespace Heavy.AllLow.R_973
set_option maxHeartbeats 6000000
set_option maxRecDepth 16384
noncomputable def base : List Nat := [16552,35008,41008,49920,52224,61440]

noncomputable def page0 : List Op := [
  .bundle [9856,10880,10624,9600] 9856 ⟨190,[0,0,0,26,15,41,26,52,26,26,26,52,26,41,78,93],45,145,[]⟩,
  .image [0,1,2,3,6,7,4,5,8,9,12,13,10,11,14,15] [9600,9856,10624,10880],
  .bundle [10504,10760] 10504 ⟨70,[0,0,0,11,3,14,3,14,11,11,11,14,11,14,33,39],20,50,[]⟩,
  .enter 16466,
  .pay ⟨116,[0,22,0,22,22,22,22,22,7,7,22,22,22,22,51,51],21,95,[]⟩,
  .image [1,0,2,3,4,5,6,7,8,9,10,11,12,13,14,15] [16466],
  .image [0,2,1,3,4,5,6,7,8,9,10,11,12,13,14,15] [16466],
  .enter 32782,
  .pay ⟨190,[0,27,27,34,27,34,27,34,27,27,27,54,27,54,88,81],21,142,[]⟩,
  .image [1,0,2,3,4,5,6,7,8,9,10,11,12,13,14,15] [32782],
  .image [0,2,1,3,4,5,6,7,8,9,10,11,12,13,14,15] [32781],
  .enter 32794,
  .pay ⟨27,[0,3,0,5,6,5,3,5,3,3,3,6,4,7,12,13],6,21,[32805,32901]⟩,
  .image [1,0,2,3,4,5,6,7,8,9,10,11,12,13,14,15] [32794],
  .image [0,1,2,3,6,7,4,5,8,9,12,13,10,11,14,15] [32793,32794],
  .image [0,2,1,3,4,5,6,7,8,9,10,11,12,13,14,15] [32794,32842],
  .bundle [32902,32899,32901,16530,16532,16529] 32902 ⟨45,[7,7,7,7,9,9,7,14,7,7,7,14,8,10,15,17],0,38,[]⟩,
  .image [0,1,2,3,6,7,4,5,8,9,12,13,10,11,14,15] [16529,16530,16532,32899,32901,32902],
  .pay ⟨219,[0,0,0,26,17,43,17,43,27,27,27,44,27,44,107,115],78,168,[16472]⟩
]
noncomputable def out0 : List Frame := []
theorem check0 : run base page0 [initial] = some out0 := by decide +kernel

noncomputable def pages : List (List Op) := [page0]
theorem certified : Certified base pages :=
  ⟨by decide +kernel, .more check0 (.nil)⟩
end Heavy.AllLow.R_973
namespace Heavy.AllLow.R_974
set_option maxHeartbeats 6000000
set_option maxRecDepth 16384
noncomputable def base : List Nat := [16560,32812,41152,49920,52224,61440]

noncomputable def page0 : List Op := [
  .enter 32850,
  .pay ⟨188,[0,24,29,29,48,53,48,48,24,24,24,24,24,48,72,77],15,149,[]⟩,
  .image [1,0,2,3,4,5,6,7,8,9,10,11,12,13,14,15] [32850],
  .enter 32794,
  .pay ⟨248,[0,41,41,53,41,41,29,58,36,36,36,36,36,65,108,113],29,190,[32865]⟩,
  .image [0,1,3,2,4,5,6,7,8,9,10,11,12,13,14,15] [32794],
  .image [1,0,2,3,4,5,6,7,8,9,10,11,12,13,14,15] [32790,32794],
  .enter 32787,
  .pay ⟨43,[6,6,8,8,8,10,6,8,6,6,6,6,9,15,17,17],0,37,[]⟩,
  .bundle [10528,9504,10784,9760] 10528 ⟨441,[0,0,53,53,66,119,31,97,66,66,66,66,66,97,198,216],93,348,[32803]⟩,
  .enter 33297,
  .pay ⟨52,[7,0,9,9,9,11,7,9,7,14,7,7,7,14,23,23],6,39,[]⟩,
  .image [0,1,2,3,4,5,6,7,9,8,10,11,12,13,14,15] [33297],
  .image [0,1,2,3,4,5,6,7,10,11,8,9,12,13,14,15] [33041,33297],
  .image [1,0,2,3,4,5,6,7,8,9,10,11,12,13,14,15] [33041,33297,33809,34833],
  .enter 16457,
  .pay ⟨98,[13,0,13,26,13,26,16,16,13,13,13,13,17,20,43,46],13,75,[16454,16518]⟩,
  .image [0,1,3,2,4,5,6,7,8,9,10,11,12,13,14,15] [16457],
  .image [1,0,2,3,4,5,6,7,8,9,10,11,12,13,14,15] [16453,16457],
  .pay ⟨718,[0,0,93,93,70,163,69,139,69,69,69,69,138,207,346,369],210,577,[32803,32899]⟩
]
noncomputable def out0 : List Frame := []
theorem check0 : run base page0 [initial] = some out0 := by decide +kernel

noncomputable def pages : List (List Op) := [page0]
theorem certified : Certified base pages :=
  ⟨by decide +kernel, .more check0 (.nil)⟩
end Heavy.AllLow.R_974
namespace Heavy.AllLow.R_975
set_option maxHeartbeats 6000000
set_option maxRecDepth 16384
noncomputable def base : List Nat := [16592,33120,41344,51712,52224,61440]

noncomputable def page0 : List Op := [
  .enter 16652,
  .pay ⟨130,[0,0,9,9,18,12,30,18,21,9,9,18,37,37,64,67],36,94,[16643]⟩,
  .image [0,2,1,3,4,5,6,7,8,9,10,11,12,13,14,15] [16652],
  .image [1,0,2,3,4,5,6,7,8,9,10,11,12,13,14,15] [16650],
  .image [0,1,3,2,4,5,6,7,8,9,10,11,12,13,14,15] [16649,16650],
  .image [0,2,1,3,4,5,6,7,8,9,10,11,12,13,14,15] [16645],
  .enter 9792,
  .pay ⟨425,[0,0,0,0,59,81,140,64,86,81,81,103,22,86,162,189],96,329,[]⟩,
  .enter 10308,
  .pay ⟨43,[0,0,6,0,6,6,12,6,6,0,0,6,13,19,19,19],12,31,[]⟩,
  .image [0,2,1,3,4,5,6,7,8,9,10,11,12,13,14,15] [10308],
  .image [1,0,2,3,4,5,6,7,8,9,10,11,12,13,14,15] [10306],
  .image [0,1,3,2,4,5,6,7,8,9,10,11,12,13,14,15] [10308],
  .enter 6304,
  .pay ⟨199,[0,0,0,0,37,33,37,70,66,9,9,51,33,66,55,84],45,154,[]⟩,
  .enter 10288,
  .pay ⟨4,[0,0,0,0,1,1,1,1,1,0,1,1,0,1,1,2],1,3,[]⟩,
  .enter 32794,
  .enter 32837,
  .pay ⟨42,[5,5,5,5,10,5,15,10,10,5,5,10,5,10,15,15],2,35,[]⟩,
  .pay ⟨226,[0,27,0,27,43,27,43,43,54,27,27,54,27,54,97,108],48,178,[32789,32901]⟩,
  .image [1,0,2,3,4,5,6,7,8,9,10,11,12,13,14,15] [32794],
  .image [0,1,3,2,4,5,6,7,8,9,10,11,12,13,14,15] [32793,32794],
  .image [0,2,1,3,4,5,6,7,8,9,10,11,12,13,14,15] [32789,32794],
  .pay ⟨34,[0,0,0,0,4,3,7,7,6,3,3,6,6,9,16,18],12,25,[6416]⟩
]
noncomputable def out0 : List Frame := []
theorem check0 : run base page0 [initial] = some out0 := by decide +kernel

noncomputable def pages : List (List Op) := [page0]
theorem certified : Certified base pages :=
  ⟨by decide +kernel, .more check0 (.nil)⟩
end Heavy.AllLow.R_975
