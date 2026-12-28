module

public import Lemma040.Route

@[expose] public section

namespace Heavy.AllLow.R_664
set_option maxHeartbeats 6000000
set_option maxRecDepth 16384
noncomputable def base : List Nat := [9504,18816,37184,43520,52224,61440]

noncomputable def page0 : List Op := [
  .pay ⟨73,[0,0,0,0,0,13,9,9,22,12,13,21,21,25,21,33],18,55,[]⟩
]
noncomputable def out0 : List Frame := []
theorem check0 : run base page0 [initial] = some out0 := by decide +kernel

noncomputable def pages : List (List Op) := [page0]
theorem certified : Certified base pages :=
  ⟨by decide +kernel, .more check0 (.nil)⟩
end Heavy.AllLow.R_664
namespace Heavy.AllLow.R_665
set_option maxHeartbeats 6000000
set_option maxRecDepth 16384
noncomputable def base : List Nat := [9504,26688,35200,36352,49200,61440]

noncomputable def page0 : List Op := [
  .enter 17537,
  .pay ⟨847,[132,0,0,0,69,169,75,132,157,264,289,264,132,232,276,333],150,697,[]⟩,
  .image [0,1,2,3,4,5,6,9,10,7,8,11,12,13,14,15] [17537],
  .image [1,0,2,3,4,5,6,7,8,9,10,11,12,13,14,15] [17153,17537],
  .image [0,2,1,3,4,5,6,7,8,9,10,11,12,13,14,15] [17154,17538],
  .image [0,1,3,2,4,5,6,7,8,9,10,11,12,13,14,15] [17156,17540],
  .enter 10264,
  .pay ⟨109,[0,0,0,21,21,22,0,12,22,12,22,33,33,43,33,45],21,88,[]⟩,
  .image [0,1,3,2,4,5,6,7,8,9,10,11,12,13,14,15] [10264],
  .image [0,2,1,3,4,5,6,7,8,9,10,11,12,13,14,15] [10260],
  .image [1,0,2,3,4,5,6,7,8,9,10,11,12,13,14,15] [10258],
  .enter 8848,
  .pay ⟨5,[0,0,0,0,1,1,0,1,1,1,1,1,1,2,2,2],1,4,[]⟩,
  .enter 32872,
  .pay ⟨16,[0,0,0,3,0,4,3,2,3,2,3,4,5,6,5,7],3,13,[]⟩,
  .image [0,1,3,2,4,5,6,7,8,9,10,11,12,13,14,15] [32872],
  .image [0,2,1,3,4,5,6,7,8,9,10,11,12,13,14,15] [32868],
  .image [1,0,2,3,4,5,6,7,8,9,10,11,12,13,14,15] [32866],
  .enter 33096,
  .pay ⟨581,[0,0,0,78,72,113,78,39,158,78,119,117,150,191,222,267],123,458,[]⟩,
  .image [0,1,3,2,4,5,6,7,8,9,10,11,12,13,14,15] [33096],
  .image [0,1,2,3,4,5,6,9,10,7,8,11,12,13,14,15] [33092,33096],
  .image [0,2,1,3,4,5,6,7,8,9,10,11,12,13,14,15] [33092,33860],
  .image [1,0,2,3,4,5,6,7,8,9,10,11,12,13,14,15] [33090,33858],
  .enter 6184,
  .pay ⟨46,[0,0,0,8,4,12,12,5,9,5,9,18,8,16,16,14],8,38,[]⟩,
  .image [0,1,3,2,4,5,6,7,8,9,10,11,12,13,14,15] [6184],
  .image [0,2,1,3,4,5,6,7,8,9,10,11,12,13,14,15] [6180],
  .image [1,0,2,3,4,5,6,7,8,9,10,11,12,13,14,15] [6178],
  .pay ⟨194,[0,0,0,0,16,42,13,29,42,29,42,58,42,68,71,87],52,155,[]⟩
]
noncomputable def out0 : List Frame := []
theorem check0 : run base page0 [initial] = some out0 := by decide +kernel

noncomputable def pages : List (List Op) := [page0]
theorem certified : Certified base pages :=
  ⟨by decide +kernel, .more check0 (.nil)⟩
end Heavy.AllLow.R_665
namespace Heavy.AllLow.R_666
set_option maxHeartbeats 6000000
set_option maxRecDepth 16384
noncomputable def base : List Nat := [9504,26688,35584,41600,52224,61440]

noncomputable def page0 : List Op := [
  .pay ⟨17,[0,0,0,0,0,3,5,4,3,4,3,5,1,8,6,5],4,13,[]⟩
]
noncomputable def out0 : List Frame := []
theorem check0 : run base page0 [initial] = some out0 := by decide +kernel

noncomputable def pages : List (List Op) := [page0]
theorem certified : Certified base pages :=
  ⟨by decide +kernel, .more check0 (.nil)⟩
end Heavy.AllLow.R_666
namespace Heavy.AllLow.R_667
set_option maxHeartbeats 6000000
set_option maxRecDepth 16384
noncomputable def base : List Nat := [9504,35584,37952,41600,52224,61440]

noncomputable def page0 : List Op := [
  .pay ⟨289,[0,0,0,0,0,49,66,27,49,27,115,66,66,76,66,159],81,208,[]⟩
]
noncomputable def out0 : List Frame := []
theorem check0 : run base page0 [initial] = some out0 := by decide +kernel

noncomputable def pages : List (List Op) := [page0]
theorem certified : Certified base pages :=
  ⟨by decide +kernel, .more check0 (.nil)⟩
end Heavy.AllLow.R_667
namespace Heavy.AllLow.R_668
set_option maxHeartbeats 6000000
set_option maxRecDepth 16384
noncomputable def base : List Nat := [9536,9600,32992,50688,59392,61440]

noncomputable def page0 : List Op := [
  .pay ⟨302,[0,0,0,0,0,91,91,91,91,18,109,12,12,115,42,133],78,224,[]⟩
]
noncomputable def out0 : List Frame := []
theorem check0 : run base page0 [initial] = some out0 := by decide +kernel

noncomputable def pages : List (List Op) := [page0]
theorem certified : Certified base pages :=
  ⟨by decide +kernel, .more check0 (.nil)⟩
end Heavy.AllLow.R_668
namespace Heavy.AllLow.R_669
set_option maxHeartbeats 6000000
set_option maxRecDepth 16384
noncomputable def base : List Nat := [9536,9600,33072,50688,59392,61440]

noncomputable def page0 : List Op := [
  .enter 7200,
  .pay ⟨86,[0,0,0,0,7,22,7,7,21,14,29,15,15,29,29,36],21,65,[]⟩,
  .image [0,1,2,3,5,4,6,7,8,9,10,11,12,13,14,15] [7200],
  .enter 8738,
  .pay ⟨108,[0,15,0,0,10,25,9,9,28,15,18,0,35,53,35,45],30,78,[]⟩,
  .image [0,1,2,3,5,4,6,7,8,9,10,11,12,13,14,15] [8738],
  .image [1,0,2,3,4,5,6,7,8,9,10,11,12,13,14,15] [8722,8738],
  .image [0,2,1,3,4,5,6,7,8,9,10,11,12,13,14,15] [8722,8738],
  .image [0,1,3,2,4,5,6,7,8,9,10,11,12,13,14,15] [8724,8740],
  .enter 16592,
  .pay ⟨124,[0,0,0,0,40,7,33,33,49,9,42,6,6,45,45,28],30,94,[]⟩,
  .image [0,1,2,3,5,4,6,7,8,9,10,11,12,13,14,15] [16592],
  .enter 32962,
  .pay ⟨9,[0,2,0,0,1,1,2,2,3,1,3,0,1,3,2,4],2,7,[]⟩,
  .image [1,0,2,3,4,5,6,7,8,9,10,11,12,13,14,15] [32962],
  .image [0,2,1,3,4,5,6,7,8,9,10,11,12,13,14,15] [32962],
  .image [0,1,3,2,4,5,6,7,8,9,10,11,12,13,14,15] [32964],
  .enter 16650,
  .bundle [16645,16705,16708,16769,16772,33029,8961,8964,9024,9088] 16645 ⟨6,[1,1,1,1,1,1,1,1,2,1,1,1,1,2,2,2],0,5,[]⟩,
  .enter 6912,
  .pay ⟨419,[0,39,0,39,53,53,30,30,167,84,69,84,84,153,132,146],90,338,[]⟩,
  .enter 16643,
  .enter 7424,
  .pay ⟨41,[0,3,0,3,5,5,3,3,14,6,12,6,6,12,15,17],9,32,[]⟩,
  .bundle [9234,9250] 9234 ⟨16,[1,3,1,2,3,3,1,4,5,3,5,1,2,5,5,5],2,13,[]⟩,
  .pay ⟨1312,[81,129,81,129,175,175,105,105,433,177,387,129,129,387,483,529],363,1126,[]⟩,
  .image [0,3,2,1,4,5,6,7,8,9,10,11,12,13,14,15] [16643],
  .image [2,1,0,3,4,5,6,7,8,9,10,11,12,13,14,15] [16643,16649],
  .pay ⟨430,[0,15,0,15,55,55,39,39,118,69,117,54,54,156,162,202],135,334,[]⟩,
  .image [1,0,2,3,4,5,6,7,8,9,10,11,12,13,14,15] [16650],
  .image [0,1,3,2,4,5,6,7,8,9,10,11,12,13,14,15] [16649,16650],
  .image [0,2,1,3,4,5,6,7,8,9,10,11,12,13,14,15] [16645,16650],
  .pay ⟨85,[0,0,0,0,10,10,6,6,22,6,18,6,21,39,33,43],30,61,[6912]⟩
]
noncomputable def out0 : List Frame := []
theorem check0 : run base page0 [initial] = some out0 := by decide +kernel

noncomputable def pages : List (List Op) := [page0]
theorem certified : Certified base pages :=
  ⟨by decide +kernel, .more check0 (.nil)⟩
end Heavy.AllLow.R_669
