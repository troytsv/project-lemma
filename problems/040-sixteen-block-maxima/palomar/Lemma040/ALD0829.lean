module

public import Lemma040.Route

@[expose] public section

namespace Heavy.AllLow.R_829
set_option maxHeartbeats 6000000
set_option maxRecDepth 16384
noncomputable def base : List Nat := [10768,16908,33376,33664,52224,61440]

noncomputable def page0 : List Op := [
  .bundle [32794,32793,33290,49170,16906,16914,33289,49169,16905,16913] 32794 ⟨140,[18,18,18,36,32,21,21,21,21,44,30,32,30,32,48,54],0,122,[]⟩,
  .image [0,1,3,2,4,5,6,7,8,9,10,11,12,13,14,15] [16905,16906,32793,32794,33289,33290],
  .enter 9730,
  .pay ⟨67,[6,15,10,10,15,9,9,9,9,28,15,15,9,24,19,21],0,61,[5633,6657]⟩,
  .image [1,0,2,3,4,5,6,7,8,9,10,11,12,13,14,15] [9730],
  .image [0,1,2,3,4,5,6,7,8,9,12,13,10,11,14,15] [9729,9730],
  .enter 16560,
  .enter 16899,
  .pay ⟨28,[4,4,4,4,5,5,5,5,5,11,4,6,4,6,9,11],0,24,[]⟩,
  .bundle [5664,6688,9760,6784,9856,5760,18592,18720,24736,24864,18624,18752,24768,24896] 5664 ⟨155,[0,0,27,27,32,27,27,27,27,59,27,32,27,32,54,54],15,140,[]⟩,
  .enter 16720,
  .pay ⟨215,[0,0,53,53,53,30,30,30,30,74,30,44,30,44,83,81],28,187,[]⟩,
  .bundle [17153,16929,17154,16930] 17153 ⟨142,[16,16,24,24,33,32,16,32,32,49,21,30,21,30,45,50],3,126,[5648]⟩,
  .image [0,1,2,3,4,7,8,5,6,9,10,11,12,13,14,15] [16929,16930,17153,17154],
  .enter 16688,
  .pay ⟨712,[0,0,88,88,178,157,44,113,113,266,69,134,69,134,270,295],151,605,[5648]⟩,
  .image [0,1,2,3,4,7,8,5,6,9,10,11,12,13,14,15] [16688],
  .pay ⟨442,[0,0,81,81,97,54,54,54,54,151,81,97,81,97,162,189],75,394,[]⟩,
  .image [0,1,2,3,4,6,5,7,8,9,10,11,12,13,14,15] [16560],
  .image [0,1,2,3,4,5,6,8,7,9,10,11,12,13,14,15] [16560,16592],
  .enter 34826,
  .bundle [16899,33283] 16899 ⟨104,[15,15,15,15,20,15,15,15,15,35,24,29,15,20,39,39],0,89,[]⟩,
  .enter 10753,
  .pay ⟨24,[3,4,5,5,3,4,4,4,4,8,5,7,4,6,6,9],0,21,[]⟩,
  .enter 32852,
  .pay ⟨208,[0,26,41,41,41,30,41,31,31,61,30,56,35,50,65,85],15,176,[]⟩,
  .image [0,1,2,3,4,6,5,7,8,9,10,11,12,13,14,15] [32852],
  .image [0,1,2,3,4,7,8,5,6,9,10,11,12,13,14,15] [32820,32852],
  .enter 40969,
  .pay ⟨25,[3,3,3,6,4,3,3,3,3,9,4,7,4,7,7,10],2,21,[]⟩,
  .enter 40965,
  .pay ⟨192,[27,27,40,40,26,30,30,30,30,60,39,53,39,53,52,72],0,168,[]⟩,
  .pay ⟨52,[0,7,9,9,9,7,7,7,7,18,14,16,7,9,16,21],6,46,[]⟩,
  .image [0,1,3,2,4,5,6,7,8,9,10,11,12,13,14,15] [34826],
  .image [1,0,2,3,4,5,6,7,8,9,10,11,12,13,14,15] [34822,34826],
  .image [0,1,2,3,4,5,6,7,8,9,12,13,10,11,14,15] [34821,34822,34825,34826],
  .enter 5634,
  .enter 10753,
  .pay ⟨568,[69,109,115,115,69,103,103,103,103,223,109,138,109,138,115,206],0,510,[]⟩,
  .bundle [16929,16899] 16899 ⟨221,[27,45,36,36,45,61,34,34,34,86,45,45,45,45,63,68],0,210,[5633]⟩,
  .image [0,1,2,3,4,6,5,7,8,9,10,11,12,13,14,15] [16929],
  .image [0,1,2,3,4,7,8,5,6,9,10,11,12,13,14,15] [16929,16961],
  .enter 17921,
  .pay ⟨241,[24,43,43,43,51,40,40,40,40,88,67,51,43,51,67,80],0,222,[]⟩,
  .image [0,1,2,3,4,5,6,7,8,9,12,13,10,11,14,15] [17921],
  .enter 18945,
  .pay ⟨480,[52,89,84,84,101,77,77,77,77,176,89,116,126,101,136,154],0,443,[]⟩,
  .image [0,1,2,3,4,5,6,7,8,9,12,13,10,11,14,15] [18945],
  .pay ⟨256,[0,48,51,51,52,48,48,48,48,100,51,52,51,52,54,99],6,247,[5633]⟩,
  .image [1,0,2,3,4,5,6,7,8,9,10,11,12,13,14,15] [5634],
  .bundle [17026,17025,33410,33409] 17026 ⟨585,[81,81,89,89,124,87,87,168,87,201,111,130,111,130,206,210],0,510,[]⟩,
  .image [0,1,2,3,4,5,6,8,7,9,10,11,12,13,14,15] [17025,17026,33409,33410],
  .image [0,1,2,3,4,7,8,5,6,9,10,11,12,13,14,15] [17025,17026,17153,17154,33409,33410,33537,33538],
  .bundle [24768,24736,24896,24864] 24768 ⟨411,[0,0,47,47,66,66,66,66,66,179,25,91,66,132,138,157],75,336,[16899]⟩,
  .image [0,1,2,3,4,5,6,7,8,9,12,13,10,11,14,15] [24736,24768,24864,24896],
  .enter 16899,
  .pay ⟨37,[6,6,6,6,7,6,6,6,6,16,6,7,6,7,12,12],0,34,[]⟩
]
noncomputable def out0 : List Frame := [⟨[],[],[18592,18624,18720,18752,24768,24736,24896,24864,16929,16930,16961,16962,33313,33314,33345,33346,17153,17154,33537,33538,17026,17025,33410,33409,5633,5634,40965,40966,40969,40970,34821,34825,34822,34826,16688,16720,16592,16560,6657,6658,9729,9730,16901,16902,32789,32790,33285,33286,32794,32793,33290,49170,16906,16914,33289,49169,16905,16913],[16899]⟩]
theorem check0 : run base page0 [initial] = some out0 := by decide +kernel

noncomputable def page1 : List Op := [
  .enter 33283,
  .pay ⟨109,[15,15,18,18,22,18,18,18,18,43,18,22,18,22,36,39],0,97,[]⟩,
  .bundle [35080,33048,41224] 35080 ⟨151,[0,0,23,23,39,13,13,30,30,66,16,39,16,39,39,59],30,134,[5640,5888]⟩,
  .image [0,1,3,2,4,5,6,7,8,9,10,11,12,13,14,15] [33048,35080,41224],
  .image [0,1,2,3,4,5,6,8,7,9,10,11,12,13,14,15] [33044,33048,35076,35080,41220,41224],
  .image [0,1,2,3,4,7,8,5,6,9,10,11,12,13,14,15] [32916,32920,33044,33048,34948,34952,35076,35080,41092,41096,41220,41224],
  .enter 9984,
  .pay ⟨187,[0,0,21,21,29,21,21,8,37,79,37,37,37,66,66,66],34,161,[33812,33816]⟩,
  .image [0,1,2,3,4,5,6,8,7,9,10,11,12,13,14,15] [9984],
  .image [0,1,2,3,4,5,6,7,8,9,12,13,10,11,14,15] [9856,9984],
  .image [0,1,2,3,4,7,8,5,6,9,10,11,12,13,14,15] [6784,6912,9856,9984],
  .enter 9736,
  .pay ⟨32,[0,0,3,7,4,3,3,3,3,13,6,6,6,10,9,14],7,28,[33812]⟩,
  .image [0,1,3,2,4,5,6,7,8,9,10,11,12,13,14,15] [9736],
  .image [0,1,2,3,4,5,6,7,8,9,12,13,10,11,14,15] [9732,9736],
  .bundle [17922,17921] 17922 ⟨404,[57,57,68,68,90,66,66,66,66,143,114,90,57,90,125,132],0,380,[]⟩,
  .image [0,1,2,3,4,5,6,7,8,9,12,13,10,11,14,15] [17921,17922],
  .bundle [17216,16992,17088,17184,17280,17056] 17216 ⟨772,[0,0,80,80,100,127,127,127,127,374,109,149,109,149,238,285],180,672,[]⟩,
  .bundle [5696,5664] 5696 ⟨95,[0,0,11,11,20,20,20,11,11,42,20,20,20,20,31,31],13,82,[]⟩,
  .image [0,1,2,3,4,7,8,5,6,9,10,11,12,13,14,15] [5664,5696],
  .bundle [5640,5636] 5640 ⟨68,[0,0,14,14,14,6,6,6,6,31,11,16,11,16,16,25],15,63,[]⟩,
  .enter 34828,
  .pay ⟨75,[0,0,14,14,13,7,7,7,7,28,14,27,5,18,19,33],15,66,[36884,36888]⟩,
  .image [0,1,2,3,4,5,6,7,8,9,12,13,10,11,14,15] [34828],
  .enter 10754,
  .pay ⟨27,[0,2,4,4,5,3,3,3,3,11,4,7,4,7,8,10],6,25,[5648]⟩,
  .image [1,0,2,3,4,5,6,7,8,9,10,11,12,13,14,15] [10754],
  .pay ⟨348,[0,0,50,50,76,37,37,37,37,137,63,76,63,76,113,137],85,326,[32796]⟩
]
noncomputable def out1 : List Frame := []
theorem check1 : run base page1 out0 = some out1 := by decide +kernel

noncomputable def pages : List (List Op) := [page0,page1]
theorem certified : Certified base pages :=
  ⟨by decide +kernel, .more check0 (.more check1 (.nil))⟩
end Heavy.AllLow.R_829
namespace Heavy.AllLow.R_830
set_option maxHeartbeats 6000000
set_option maxRecDepth 16384
noncomputable def base : List Nat := [10768,24736,35008,49920,52224,61440]

noncomputable def page0 : List Op := [
  .pay ⟨81,[0,0,0,0,17,10,10,10,7,17,17,27,17,27,34,34],20,61,[]⟩
]
noncomputable def out0 : List Frame := []
theorem check0 : run base page0 [initial] = some out0 := by decide +kernel

noncomputable def pages : List (List Op) := [page0]
theorem certified : Certified base pages :=
  ⟨by decide +kernel, .more check0 (.nil)⟩
end Heavy.AllLow.R_830
namespace Heavy.AllLow.R_831
set_option maxHeartbeats 6000000
set_option maxRecDepth 16384
noncomputable def base : List Nat := [10768,32796,33376,33664,52224,61440]

noncomputable def page0 : List Op := [
  .bundle [32787,33283] 32787 ⟨29,[4,4,4,4,8,4,4,4,4,8,4,4,9,9,9,13],0,25,[]⟩,
  .enter 34819,
  .pay ⟨52,[8,8,9,9,14,8,8,8,8,16,8,16,11,11,14,20],0,47,[]⟩,
  .image [0,1,2,3,4,5,6,7,8,9,12,13,10,11,14,15] [34819],
  .bundle [32914,32913,33410,33409] 32914 ⟨100,[12,12,16,16,28,15,15,27,15,30,21,21,21,21,30,40],0,88,[]⟩,
  .image [0,1,2,3,4,5,6,8,7,9,10,11,12,13,14,15] [32913,32914,33409,33410],
  .image [0,1,2,3,4,7,8,5,6,9,10,11,12,13,14,15] [32913,32914,33041,33042,33537,33538],
  .enter 41218,
  .enter 38913,
  .pay ⟨472,[74,58,77,77,151,65,65,36,94,175,74,148,83,141,83,167],5,409,[41090]⟩,
  .enter 36881,
  .pay ⟨2179,[232,258,381,381,613,347,347,334,360,681,329,561,530,556,627,804],0,1926,[41985]⟩,
  .enter 34881,
  .pay ⟨77,[9,9,19,19,19,10,19,10,19,20,10,19,10,19,20,30],0,68,[]⟩,
  .image [0,1,2,3,4,6,5,7,8,9,10,11,12,13,14,15] [34881],
  .pay ⟨232,[0,18,41,41,50,32,32,32,50,73,41,50,32,59,73,105],27,196,[34945]⟩,
  .image [0,1,2,3,4,5,6,8,7,9,10,11,12,13,14,15] [41218],
  .image [1,0,2,3,4,5,6,7,8,9,10,11,12,13,14,15] [41090,41218],
  .image [0,1,2,3,4,5,6,7,8,9,12,13,10,11,14,15] [41089,41090,41217,41218],
  .image [0,1,2,3,4,7,8,5,6,9,10,11,12,13,14,15] [34945,34946,35073,35074,41089,41090,41217,41218],
  .bundle [16901,16902] 16901 ⟨269,[30,30,70,40,69,40,40,40,40,82,57,59,57,59,87,107],3,236,[]⟩,
  .image [0,1,3,2,4,5,6,7,8,9,10,11,12,13,14,15] [16901,16902],
  .enter 16592,
  .bundle [33809,16913] 16913 ⟨474,[59,34,79,79,138,74,74,74,74,148,118,118,59,118,143,178],11,429,[36882]⟩,
  .image [0,1,2,3,4,5,6,7,8,9,12,13,10,11,14,15] [33809],
  .image [1,0,2,3,4,5,6,7,8,9,10,11,12,13,14,15] [33809,36881],
  .enter 32790,
  .pay ⟨72,[8,9,18,9,18,11,11,11,11,22,16,16,16,16,24,28],0,64,[32793]⟩,
  .image [0,1,3,2,4,5,6,7,8,9,10,11,12,13,14,15] [32790],
  .image [1,0,2,3,4,5,6,7,8,9,10,11,12,13,14,15] [32790,32794],
  .pay ⟨180,[0,0,28,28,44,25,25,25,25,50,27,43,27,43,70,80],32,164,[5648]⟩,
  .image [0,1,2,3,4,6,5,7,8,9,10,11,12,13,14,15] [16592],
  .image [0,1,2,3,4,5,6,8,7,9,10,11,12,13,14,15] [16560,16592],
  .bundle [5640,5636] 5640 ⟨122,[0,0,28,28,28,11,11,11,11,50,28,28,28,28,28,50],16,106,[]⟩,
  .pay ⟨482,[0,0,84,84,113,57,57,57,57,143,84,113,84,113,168,225],87,422,[]⟩
]
noncomputable def out0 : List Frame := []
theorem check0 : run base page0 [initial] = some out0 := by decide +kernel

noncomputable def pages : List (List Op) := [page0]
theorem certified : Certified base pages :=
  ⟨by decide +kernel, .more check0 (.nil)⟩
end Heavy.AllLow.R_831
namespace Heavy.AllLow.R_832
set_option maxHeartbeats 6000000
set_option maxRecDepth 16384
noncomputable def base : List Nat := [10784,16560,41152,49920,52224,61440]

noncomputable def page0 : List Op := [
  .pay ⟨322,[0,0,0,0,27,94,27,54,60,67,60,67,60,94,147,147],81,241,[]⟩
]
noncomputable def out0 : List Frame := []
theorem check0 : run base page0 [initial] = some out0 := by decide +kernel

noncomputable def pages : List (List Op) := [page0]
theorem certified : Certified base pages :=
  ⟨by decide +kernel, .more check0 (.nil)⟩
end Heavy.AllLow.R_832
namespace Heavy.AllLow.R_833
set_option maxHeartbeats 6000000
set_option maxRecDepth 16384
noncomputable def base : List Nat := [10784,16608,41152,49920,52224,61440]

noncomputable def page0 : List Op := [
  .pay ⟨31,[0,0,0,0,0,8,8,8,1,5,1,5,9,13,10,15],8,23,[]⟩
]
noncomputable def out0 : List Frame := []
theorem check0 : run base page0 [initial] = some out0 := by decide +kernel

noncomputable def pages : List (List Op) := [page0]
theorem certified : Certified base pages :=
  ⟨by decide +kernel, .more check0 (.nil)⟩
end Heavy.AllLow.R_833
namespace Heavy.AllLow.R_834
set_option maxHeartbeats 6000000
set_option maxRecDepth 16384
noncomputable def base : List Nat := [10784,32824,41152,49920,52224,61440]

noncomputable def page0 : List Op := [
  .pay ⟨322,[0,0,0,27,27,94,27,27,60,67,60,67,60,94,120,174],81,241,[]⟩
]
noncomputable def out0 : List Frame := []
theorem check0 : run base page0 [initial] = some out0 := by decide +kernel

noncomputable def pages : List (List Op) := [page0]
theorem certified : Certified base pages :=
  ⟨by decide +kernel, .more check0 (.nil)⟩
end Heavy.AllLow.R_834
namespace Heavy.AllLow.R_835
set_option maxHeartbeats 6000000
set_option maxRecDepth 16384
noncomputable def base : List Nat := [10784,32944,41152,49920,52224,61440]

noncomputable def page0 : List Op := [
  .pay ⟨46,[0,0,0,0,3,13,3,6,9,10,9,10,9,13,18,24],12,34,[]⟩
]
noncomputable def out0 : List Frame := []
theorem check0 : run base page0 [initial] = some out0 := by decide +kernel

noncomputable def pages : List (List Op) := [page0]
theorem certified : Certified base pages :=
  ⟨by decide +kernel, .more check0 (.nil)⟩
end Heavy.AllLow.R_835
namespace Heavy.AllLow.R_836
set_option maxHeartbeats 6000000
set_option maxRecDepth 16384
noncomputable def base : List Nat := [10816,10880,32992,49920,52224,61440]

noncomputable def page0 : List Op := [
  .pay ⟨80,[0,0,0,0,0,25,25,25,6,25,6,25,6,25,12,37],18,62,[]⟩
]
noncomputable def out0 : List Frame := []
theorem check0 : run base page0 [initial] = some out0 := by decide +kernel

noncomputable def pages : List (List Op) := [page0]
theorem certified : Certified base pages :=
  ⟨by decide +kernel, .more check0 (.nil)⟩
end Heavy.AllLow.R_836
namespace Heavy.AllLow.R_837
set_option maxHeartbeats 6000000
set_option maxRecDepth 16384
noncomputable def base : List Nat := [10816,13344,19584,36352,57600,61440]

noncomputable def page0 : List Op := [
  .pay ⟨80,[0,0,0,0,0,18,11,7,0,18,25,25,34,34,23,23],21,59,[]⟩
]
noncomputable def out0 : List Frame := []
theorem check0 : run base page0 [initial] = some out0 := by decide +kernel

noncomputable def pages : List (List Op) := [page0]
theorem certified : Certified base pages :=
  ⟨by decide +kernel, .more check0 (.nil)⟩
end Heavy.AllLow.R_837
namespace Heavy.AllLow.R_838
set_option maxHeartbeats 6000000
set_option maxRecDepth 16384
noncomputable def base : List Nat := [10816,19584,36352,37056,57600,61440]

noncomputable def page0 : List Op := [
  .pay ⟨107,[0,0,0,0,0,0,25,25,8,25,25,50,25,33,33,33],24,83,[]⟩
]
noncomputable def out0 : List Frame := []
theorem check0 : run base page0 [initial] = some out0 := by decide +kernel

noncomputable def pages : List (List Op) := [page0]
theorem certified : Certified base pages :=
  ⟨by decide +kernel, .more check0 (.nil)⟩
end Heavy.AllLow.R_838
namespace Heavy.AllLow.R_839
set_option maxHeartbeats 6000000
set_option maxRecDepth 16384
noncomputable def base : List Nat := [10880,11008,13376,34176,52224,61440]

noncomputable def page0 : List Op := [
  .pay ⟨8,[0,0,0,0,0,0,1,2,2,2,3,3,1,3,1,3],2,6,[]⟩
]
noncomputable def out0 : List Frame := []
theorem check0 : run base page0 [initial] = some out0 := by decide +kernel

noncomputable def pages : List (List Op) := [page0]
theorem certified : Certified base pages :=
  ⟨by decide +kernel, .more check0 (.nil)⟩
end Heavy.AllLow.R_839
namespace Heavy.AllLow.R_840
set_option maxHeartbeats 6000000
set_option maxRecDepth 16384
noncomputable def base : List Nat := [10880,11008,21024,34368,52224,61440]

noncomputable def page0 : List Op := [
  .pay ⟨69,[0,0,0,0,0,20,20,7,7,34,20,14,20,14,20,20],15,54,[]⟩
]
noncomputable def out0 : List Frame := []
theorem check0 : run base page0 [initial] = some out0 := by decide +kernel

noncomputable def pages : List (List Op) := [page0]
theorem certified : Certified base pages :=
  ⟨by decide +kernel, .more check0 (.nil)⟩
end Heavy.AllLow.R_840
namespace Heavy.AllLow.R_841
set_option maxHeartbeats 6000000
set_option maxRecDepth 16384
noncomputable def base : List Nat := [10880,11008,24656,34912,52224,61440]

noncomputable def page0 : List Op := [
  .pay ⟨53,[0,0,0,0,10,10,10,3,7,10,10,20,10,20,20,20],13,40,[]⟩
]
noncomputable def out0 : List Frame := []
theorem check0 : run base page0 [initial] = some out0 := by decide +kernel

noncomputable def pages : List (List Op) := [page0]
theorem certified : Certified base pages :=
  ⟨by decide +kernel, .more check0 (.nil)⟩
end Heavy.AllLow.R_841
namespace Heavy.AllLow.R_842
set_option maxHeartbeats 6000000
set_option maxRecDepth 16384
noncomputable def base : List Nat := [10880,11008,24672,34368,52224,61440]

noncomputable def page0 : List Op := [
  .enter 6224,
  .pay ⟨614,[0,0,0,0,100,45,145,67,67,134,200,234,100,179,245,200],135,479,[]⟩,
  .image [0,1,2,4,3,5,6,7,8,9,10,11,12,13,14,15] [6224],
  .image [0,1,3,2,4,5,6,7,8,9,10,11,12,13,14,15] [6216],
  .image [0,2,1,3,4,5,6,7,8,9,10,11,12,13,14,15] [6212],
  .image [1,0,2,3,4,5,6,7,8,9,10,11,12,13,14,15] [6210],
  .enter 9236,
  .enter 9219,
  .pay ⟨136,[19,19,19,14,19,22,22,19,19,38,38,38,38,46,46,38],0,117,[]⟩,
  .image [0,3,2,1,4,5,6,7,8,9,10,11,12,13,14,15] [9219],
  .image [1,0,2,3,4,5,6,7,8,9,10,11,12,13,14,15] [9225],
  .enter 16914,
  .pay ⟨233,[15,35,35,15,55,35,50,24,24,68,70,68,20,73,75,70],25,193,[]⟩,
  .image [0,1,4,3,2,5,6,7,8,9,10,11,12,13,14,15] [16914],
  .image [1,0,2,3,4,5,6,7,8,9,10,11,12,13,14,15] [16902,16914],
  .image [0,3,2,1,4,5,6,7,8,9,10,11,12,13,14,15] [16902,16914],
  .pay ⟨222,[0,0,29,0,29,17,28,17,17,51,63,57,46,97,80,80],62,177,[]⟩,
  .image [0,2,1,3,4,5,6,7,8,9,10,11,12,13,14,15] [9236],
  .image [0,1,2,4,3,5,6,7,8,9,10,11,12,13,14,15] [9234,9236],
  .image [1,0,2,3,4,5,6,7,8,9,10,11,12,13,14,15] [9226,9234],
  .image [0,1,3,2,4,5,6,7,8,9,10,11,12,13,14,15] [9225,9226,9236],
  .image [0,2,1,3,4,5,6,7,8,9,10,11,12,13,14,15] [9221],
  .enter 16914,
  .pay ⟨859,[80,155,80,80,155,115,235,102,102,279,235,239,80,239,270,315],70,709,[]⟩,
  .image [1,0,2,3,4,5,6,7,8,9,10,11,12,13,14,15] [16914],
  .image [0,1,2,4,3,5,6,7,8,9,10,11,12,13,14,15] [16913,16914],
  .image [0,2,1,3,4,5,6,7,8,9,10,11,12,13,14,15] [16906,16914],
  .image [0,1,3,2,4,5,6,7,8,9,10,11,12,13,14,15] [16905,16906,16916],
  .image [0,2,1,3,4,5,6,7,8,9,10,11,12,13,14,15] [16901],
  .enter 33184,
  .pay ⟨86,[0,0,0,0,0,13,15,13,13,28,15,26,13,39,26,28],19,67,[]⟩,
  .enter 33216,
  .pay ⟨226,[0,0,0,0,0,19,63,44,44,75,31,75,31,94,50,75],57,169,[]⟩,
  .enter 16832,
  .pay ⟨37,[0,0,0,0,0,0,15,11,11,12,4,11,2,13,16,6],9,28,[]⟩,
  .pay ⟨102,[0,0,0,0,0,11,14,11,11,33,22,41,11,44,33,33],36,77,[]⟩
]
noncomputable def out0 : List Frame := []
theorem check0 : run base page0 [initial] = some out0 := by decide +kernel

noncomputable def pages : List (List Op) := [page0]
theorem certified : Certified base pages :=
  ⟨by decide +kernel, .more check0 (.nil)⟩
end Heavy.AllLow.R_842
namespace Heavy.AllLow.R_843
set_option maxHeartbeats 6000000
set_option maxRecDepth 16384
noncomputable def base : List Nat := [10880,11008,34176,37440,52224,61440]

noncomputable def page0 : List Op := [
  .pay ⟨8,[0,0,0,0,0,0,1,2,2,3,2,3,1,3,1,3],2,6,[]⟩
]
noncomputable def out0 : List Frame := []
theorem check0 : run base page0 [initial] = some out0 := by decide +kernel

noncomputable def pages : List (List Op) := [page0]
theorem certified : Certified base pages :=
  ⟨by decide +kernel, .more check0 (.nil)⟩
end Heavy.AllLow.R_843
namespace Heavy.AllLow.R_844
set_option maxHeartbeats 6000000
set_option maxRecDepth 16384
noncomputable def base : List Nat := [10880,11008,34176,41056,52224,61440]

noncomputable def page0 : List Op := [
  .pay ⟨104,[0,0,0,0,0,7,7,31,31,31,31,31,7,45,7,45],28,76,[]⟩
]
noncomputable def out0 : List Frame := []
theorem check0 : run base page0 [initial] = some out0 := by decide +kernel

noncomputable def pages : List (List Op) := [page0]
theorem certified : Certified base pages :=
  ⟨by decide +kernel, .more check0 (.nil)⟩
end Heavy.AllLow.R_844
namespace Heavy.AllLow.R_845
set_option maxHeartbeats 6000000
set_option maxRecDepth 16384
noncomputable def base : List Nat := [10880,11008,34368,41008,52224,61440]

noncomputable def page0 : List Op := [
  .enter 16920,
  .pay ⟨37,[0,0,0,5,5,0,5,1,6,12,5,7,10,17,15,15],10,27,[]⟩,
  .image [0,1,2,3,5,4,6,7,8,9,10,11,12,13,14,15] [16920],
  .image [0,1,3,2,4,5,6,7,8,9,10,11,12,13,14,15] [16920,16936],
  .image [0,2,1,3,4,5,6,7,8,9,10,11,12,13,14,15] [16916,16932],
  .image [1,0,2,3,4,5,6,7,8,9,10,11,12,13,14,15] [16914,16930],
  .enter 6224,
  .pay ⟨80,[0,0,0,0,13,9,13,7,7,23,26,27,13,23,26,35],18,62,[]⟩,
  .image [0,1,2,3,5,4,6,7,8,9,10,11,12,13,14,15] [6224],
  .enter 9222,
  .pay ⟨73,[0,11,11,0,6,6,6,6,11,23,17,17,17,34,17,29],16,57,[9225]⟩,
  .image [1,0,2,3,4,5,6,7,8,9,10,11,12,13,14,15] [9222],
  .image [0,1,3,2,4,5,6,7,8,9,10,11,12,13,14,15] [9221,9222],
  .image [0,2,1,3,4,5,6,7,8,9,10,11,12,13,14,15] [9221,9226],
  .enter 33154,
  .pay ⟨562,[0,101,0,0,60,60,76,101,101,177,152,177,22,183,98,259],126,436,[]⟩,
  .image [1,0,2,3,4,5,6,7,8,9,10,11,12,13,14,15] [33154],
  .image [0,2,1,3,4,5,6,7,8,9,10,11,12,13,14,15] [33154],
  .image [0,1,3,2,4,5,6,7,8,9,10,11,12,13,14,15] [33156],
  .enter 33168,
  .pay ⟨64,[0,0,0,0,17,0,5,17,17,22,10,22,5,22,10,27],15,49,[]⟩,
  .image [0,1,2,3,5,4,6,7,8,9,10,11,12,13,14,15] [33168],
  .enter 9236,
  .pay ⟨346,[0,0,39,0,64,25,26,25,39,90,90,89,64,153,89,140],103,268,[]⟩,
  .image [0,1,2,3,5,4,6,7,8,9,10,11,12,13,14,15] [9236],
  .image [0,2,1,3,4,5,6,7,8,9,10,11,12,13,14,15] [9236,9252],
  .image [1,0,2,3,4,5,6,7,8,9,10,11,12,13,14,15] [9234,9250],
  .image [0,1,3,2,4,5,6,7,8,9,10,11,12,13,14,15] [9236,9252],
  .enter 16944,
  .pay ⟨24,[0,0,0,0,5,5,5,2,2,9,5,4,5,9,5,10],5,19,[]⟩,
  .pay ⟨114,[0,0,0,0,9,9,13,13,13,39,26,39,13,48,26,48],40,87,[]⟩
]
noncomputable def out0 : List Frame := []
theorem check0 : run base page0 [initial] = some out0 := by decide +kernel

noncomputable def pages : List (List Op) := [page0]
theorem certified : Certified base pages :=
  ⟨by decide +kernel, .more check0 (.nil)⟩
end Heavy.AllLow.R_845
namespace Heavy.AllLow.R_846
set_option maxHeartbeats 6000000
set_option maxRecDepth 16384
noncomputable def base : List Nat := [10880,11008,34912,40984,52224,61440]

noncomputable def page0 : List Op := [
  .enter 6162,
  .enter 6153,
  .pay ⟨655,[94,94,0,94,94,77,77,65,65,130,94,236,188,224,188,265],72,518,[]⟩,
  .image [2,1,0,3,4,5,6,7,8,9,10,11,12,13,14,15] [6153],
  .enter 16944,
  .pay ⟨1012,[5,160,5,100,260,165,70,86,86,267,225,392,160,267,320,385],190,817,[]⟩,
  .image [0,1,2,3,4,6,5,7,8,9,10,11,12,13,14,15] [16944],
  .enter 9250,
  .pay ⟨54,[0,10,0,5,10,10,5,5,10,15,10,20,10,20,10,20],9,45,[10245]⟩,
  .image [0,1,2,3,4,6,5,7,8,9,10,11,12,13,14,15] [9250],
  .bundle [33283,33286] 33283 ⟨20,[3,4,3,3,4,3,3,3,3,6,4,7,4,6,4,7],0,17,[]⟩,
  .pay ⟨89,[0,12,0,6,18,6,6,6,11,17,18,41,18,29,24,36],24,71,[10245,33154]⟩,
  .image [0,1,2,4,3,5,6,7,8,9,10,11,12,13,14,15] [6162],
  .image [1,0,2,3,4,5,6,7,8,9,10,11,12,13,14,15] [6154,6162],
  .image [0,1,2,5,6,3,4,7,8,9,12,13,10,11,14,15] [6153,6154,6161,6162],
  .image [0,2,1,3,4,5,6,7,8,9,10,11,12,13,14,15] [6154,6162,9250,9282],
  .enter 6192,
  .pay ⟨136,[0,0,0,25,30,30,25,8,8,16,5,46,30,66,30,55],35,101,[]⟩,
  .image [0,1,2,3,4,6,5,7,8,9,10,11,12,13,14,15] [6192],
  .image [0,1,2,4,3,5,6,7,8,9,10,11,12,13,14,15] [6192,6224],
  .image [0,1,2,5,6,3,4,7,8,9,12,13,10,11,14,15] [6184,6192,6216,6224],
  .enter 33168,
  .pay ⟨28,[0,0,0,0,8,2,2,8,8,8,1,11,2,10,3,13],7,21,[]⟩,
  .image [0,1,2,4,3,5,6,7,8,9,10,11,12,13,14,15] [33168],
  .image [0,1,2,5,6,3,4,7,8,9,12,13,10,11,14,15] [33160,33168],
  .enter 33156,
  .pay ⟨28,[0,0,7,2,2,2,2,7,7,7,2,11,2,11,4,13],6,22,[33283]⟩,
  .image [0,2,1,3,4,5,6,7,8,9,10,11,12,13,14,15] [33156],
  .image [1,0,2,3,4,5,6,7,8,9,10,11,12,13,14,15] [33154],
  .enter 33348,
  .bundle [16976,16968] 16976 ⟨2244,[245,245,265,530,530,275,540,267,267,554,285,604,490,819,530,825],110,1889,[33283]⟩,
  .enter 16944,
  .pay ⟨143,[0,0,23,17,23,23,23,17,17,40,17,51,17,51,40,57],29,114,[33283]⟩,
  .image [0,1,2,4,3,5,6,7,8,9,10,11,12,13,14,15] [16944],
  .enter 9312,
  .pay ⟨152,[0,0,0,17,17,31,31,6,22,28,31,59,11,59,42,59],34,118,[]⟩,
  .enter 9536,
  .pay ⟨323,[0,0,0,31,31,63,63,10,63,73,63,136,0,104,63,157],93,230,[]⟩,
  .image [0,1,2,3,4,5,6,8,7,9,10,11,12,13,14,15] [9536],
  .bundle [33283,33313,33314] 33283 ⟨6,[1,1,1,1,1,1,1,1,1,2,1,2,1,2,1,2],0,5,[]⟩,
  .pay ⟨461,[0,0,39,31,31,18,57,31,39,109,70,158,70,171,140,228],163,368,[]⟩,
  .image [0,1,2,3,4,6,5,7,8,9,10,11,12,13,14,15] [33348],
  .image [0,2,1,3,4,5,6,7,8,9,10,11,12,13,14,15] [33316,33348],
  .image [0,1,2,5,6,3,4,7,8,9,12,13,10,11,14,15] [33314,33316,33346,33348],
  .image [1,0,2,3,4,5,6,7,8,9,10,11,12,13,14,15] [33290,33298,33314,33346],
  .bundle [33285,33283,33286] 33285 ⟨141,[23,23,23,23,23,23,23,23,23,47,24,48,24,48,26,49],0,119,[]⟩,
  .enter 6168,
  .pay ⟨152,[0,0,0,31,31,17,17,6,22,28,11,59,31,59,42,59],34,118,[]⟩,
  .image [0,1,2,5,6,3,4,7,8,9,12,13,10,11,14,15] [6168],
  .bundle [16936,16944,16968,16976] 16936 ⟨74,[5,5,5,10,10,10,10,10,10,20,10,30,10,30,20,25],14,60,[]⟩,
  .pay ⟨90,[0,0,0,7,7,7,7,11,11,22,11,40,11,40,22,36],32,69,[]⟩
]
noncomputable def out0 : List Frame := []
theorem check0 : run base page0 [initial] = some out0 := by decide +kernel

noncomputable def pages : List (List Op) := [page0]
theorem certified : Certified base pages :=
  ⟨by decide +kernel, .more check0 (.nil)⟩
end Heavy.AllLow.R_846
namespace Heavy.AllLow.R_847
set_option maxHeartbeats 6000000
set_option maxRecDepth 16384
noncomputable def base : List Nat := [10880,13344,17984,41728,52224,61440]

noncomputable def page0 : List Op := [
  .pay ⟨113,[0,0,0,0,0,28,12,9,9,21,40,37,28,46,40,37],27,86,[]⟩
]
noncomputable def out0 : List Frame := []
theorem check0 : run base page0 [initial] = some out0 := by decide +kernel

noncomputable def pages : List (List Op) := [page0]
theorem certified : Certified base pages :=
  ⟨by decide +kernel, .more check0 (.nil)⟩
end Heavy.AllLow.R_847
namespace Heavy.AllLow.R_848
set_option maxHeartbeats 6000000
set_option maxRecDepth 16384
noncomputable def base : List Nat := [10880,13344,33984,41728,52224,61440]

noncomputable def page0 : List Op := [
  .pay ⟨134,[0,0,0,0,0,26,26,27,26,27,52,27,26,53,26,52],29,105,[]⟩
]
noncomputable def out0 : List Frame := []
theorem check0 : run base page0 [initial] = some out0 := by decide +kernel

noncomputable def pages : List (List Op) := [page0]
theorem certified : Certified base pages :=
  ⟨by decide +kernel, .more check0 (.nil)⟩
end Heavy.AllLow.R_848
namespace Heavy.AllLow.R_849
set_option maxHeartbeats 6000000
set_option maxRecDepth 16384
noncomputable def base : List Nat := [10880,13376,17792,41728,52224,61440]

noncomputable def page0 : List Op := [
  .pay ⟨74,[0,0,0,0,0,0,22,12,12,9,25,22,22,31,25,22],18,56,[]⟩
]
noncomputable def out0 : List Frame := []
theorem check0 : run base page0 [initial] = some out0 := by decide +kernel

noncomputable def pages : List (List Op) := [page0]
theorem certified : Certified base pages :=
  ⟨by decide +kernel, .more check0 (.nil)⟩
end Heavy.AllLow.R_849
namespace Heavy.AllLow.R_850
set_option maxHeartbeats 6000000
set_option maxRecDepth 16384
noncomputable def base : List Nat := [10880,13376,34912,41728,52224,61440]

noncomputable def page0 : List Op := [
  .pay ⟨104,[0,0,0,0,0,0,31,7,7,14,31,38,31,45,31,38],28,76,[]⟩
]
noncomputable def out0 : List Frame := []
theorem check0 : run base page0 [initial] = some out0 := by decide +kernel

noncomputable def pages : List (List Op) := [page0]
theorem certified : Certified base pages :=
  ⟨by decide +kernel, .more check0 (.nil)⟩
end Heavy.AllLow.R_850
namespace Heavy.AllLow.R_851
set_option maxHeartbeats 6000000
set_option maxRecDepth 16384
noncomputable def base : List Nat := [10880,16536,32992,49920,52224,61440]

noncomputable def page0 : List Op := [
  .pay ⟨247,[0,0,0,27,27,27,27,82,42,55,42,55,42,55,111,111],54,193,[]⟩
]
noncomputable def out0 : List Frame := []
theorem check0 : run base page0 [initial] = some out0 := by decide +kernel

noncomputable def pages : List (List Op) := [page0]
theorem certified : Certified base pages :=
  ⟨by decide +kernel, .more check0 (.nil)⟩
end Heavy.AllLow.R_851
namespace Heavy.AllLow.R_852
set_option maxHeartbeats 6000000
set_option maxRecDepth 16384
noncomputable def base : List Nat := [10880,16560,41152,49920,52224,61440]

noncomputable def page0 : List Op := [
  .pay ⟨90,[0,0,0,0,13,13,13,29,13,16,13,16,13,29,39,39],22,68,[]⟩
]
noncomputable def out0 : List Frame := []
theorem check0 : run base page0 [initial] = some out0 := by decide +kernel

noncomputable def pages : List (List Op) := [page0]
theorem certified : Certified base pages :=
  ⟨by decide +kernel, .more check0 (.nil)⟩
end Heavy.AllLow.R_852
namespace Heavy.AllLow.R_853
set_option maxHeartbeats 6000000
set_option maxRecDepth 16384
noncomputable def base : List Nat := [10880,16592,32992,49920,52224,61440]

noncomputable def page0 : List Op := [
  .pay ⟨113,[0,0,0,0,9,9,18,35,21,26,21,26,21,26,51,51],27,86,[]⟩
]
noncomputable def out0 : List Frame := []
theorem check0 : run base page0 [initial] = some out0 := by decide +kernel

noncomputable def pages : List (List Op) := [page0]
theorem certified : Certified base pages :=
  ⟨by decide +kernel, .more check0 (.nil)⟩
end Heavy.AllLow.R_853
namespace Heavy.AllLow.R_854
set_option maxHeartbeats 6000000
set_option maxRecDepth 16384
noncomputable def base : List Nat := [10880,16608,32992,49920,52224,61440]

noncomputable def page0 : List Op := [
  .pay ⟨91,[0,0,0,0,0,27,27,43,15,16,15,16,15,16,30,30],18,73,[]⟩
]
noncomputable def out0 : List Frame := []
theorem check0 : run base page0 [initial] = some out0 := by decide +kernel

noncomputable def pages : List (List Op) := [page0]
theorem certified : Certified base pages :=
  ⟨by decide +kernel, .more check0 (.nil)⟩
end Heavy.AllLow.R_854
namespace Heavy.AllLow.R_855
set_option maxHeartbeats 6000000
set_option maxRecDepth 16384
noncomputable def base : List Nat := [10880,16992,29696,36352,51456,61440]

noncomputable def page0 : List Op := [
  .pay ⟨86,[0,0,0,0,0,8,8,0,0,35,27,27,27,27,35,27],24,62,[]⟩
]
noncomputable def out0 : List Frame := []
theorem check0 : run base page0 [initial] = some out0 := by decide +kernel

noncomputable def pages : List (List Op) := [page0]
theorem certified : Certified base pages :=
  ⟨by decide +kernel, .more check0 (.nil)⟩
end Heavy.AllLow.R_855
namespace Heavy.AllLow.R_856
set_option maxHeartbeats 6000000
set_option maxRecDepth 16384
noncomputable def base : List Nat := [10880,17792,24672,41728,52224,61440]

noncomputable def page0 : List Op := [
  .enter 32964,
  .pay ⟨82,[0,0,28,0,0,1,29,28,14,14,14,14,11,26,26,39],14,68,[]⟩,
  .image [0,1,2,3,4,6,5,7,8,9,10,11,12,13,14,15] [32964],
  .image [0,2,1,3,4,5,6,7,8,9,10,11,12,13,14,15] [32932,32964],
  .image [1,0,2,3,4,5,6,7,8,9,10,11,12,13,14,15] [32930,32962],
  .image [0,1,3,2,4,5,6,7,8,9,10,11,12,13,14,15] [32932,32964],
  .image [0,1,2,4,3,5,6,7,8,9,10,11,12,13,14,15] [32936,32968],
  .enter 9236,
  .pay ⟨153,[0,0,21,0,21,4,4,35,14,21,35,21,51,76,69,51],42,111,[]⟩,
  .image [0,2,1,3,4,5,6,7,8,9,10,11,12,13,14,15] [9236],
  .image [0,1,2,4,3,5,6,7,8,9,10,11,12,13,14,15] [9234,9236],
  .image [0,1,2,3,4,5,6,7,11,10,9,8,12,14,13,15] [9226,9228,9234,9236],
  .image [1,0,2,3,4,5,6,7,8,9,10,11,12,13,14,15] [9226,9234,16906,16914],
  .image [0,1,3,2,4,5,6,7,8,9,10,11,12,13,14,15] [9225,9226,9236,16905,16906,16916],
  .image [0,2,1,3,4,5,6,7,8,9,10,11,12,13,14,15] [9221,16901],
  .enter 6464,
  .pay ⟨89,[0,0,0,0,0,5,28,23,23,23,23,23,23,28,28,23],15,74,[]⟩,
  .image [0,1,2,3,4,6,5,7,8,9,10,11,12,13,14,15] [6464],
  .enter 9296,
  .pay ⟨127,[0,0,0,0,18,0,18,30,12,18,30,18,43,61,55,43],36,91,[]⟩,
  .image [0,1,2,3,4,6,5,7,8,9,10,11,12,13,14,15] [9296],
  .image [0,1,2,4,3,5,6,7,8,9,10,11,12,13,14,15] [9264,9296],
  .image [0,1,2,3,4,5,6,7,11,10,9,8,12,14,13,15] [9256,9264,9288,9296],
  .image [0,1,3,2,4,5,6,7,8,9,10,11,12,13,14,15] [9256,9288,16936,16968],
  .image [0,2,1,3,4,5,6,7,8,9,10,11,12,13,14,15] [9252,9284,16932,16964],
  .image [1,0,2,3,4,5,6,7,8,9,10,11,12,13,14,15] [9250,9282,16930,16962],
  .enter 32992,
  .pay ⟨40,[0,0,0,0,0,11,11,11,7,7,7,7,8,15,15,11],7,33,[]⟩,
  .pay ⟨34,[0,0,0,0,0,3,3,6,6,6,6,6,7,16,16,13],12,28,[5664,5696]⟩
]
noncomputable def out0 : List Frame := []
theorem check0 : run base page0 [initial] = some out0 := by decide +kernel

noncomputable def pages : List (List Op) := [page0]
theorem certified : Certified base pages :=
  ⟨by decide +kernel, .more check0 (.nil)⟩
end Heavy.AllLow.R_856
namespace Heavy.AllLow.R_857
set_option maxHeartbeats 6000000
set_option maxRecDepth 16384
noncomputable def base : List Nat := [10880,17792,37056,41728,52224,61440]

noncomputable def page0 : List Op := [
  .pay ⟨5,[0,0,0,0,0,0,2,2,1,1,1,1,2,1,1,2],1,4,[]⟩
]
noncomputable def out0 : List Frame := []
theorem check0 : run base page0 [initial] = some out0 := by decide +kernel

noncomputable def pages : List (List Op) := [page0]
theorem certified : Certified base pages :=
  ⟨by decide +kernel, .more check0 (.nil)⟩
end Heavy.AllLow.R_857
namespace Heavy.AllLow.R_858
set_option maxHeartbeats 6000000
set_option maxRecDepth 16384
noncomputable def base : List Nat := [10880,17984,20864,41728,52224,61440]

noncomputable def page0 : List Op := [
  .pay ⟨8,[0,0,0,0,0,0,1,2,2,3,1,1,2,3,3,3],2,6,[]⟩
]
noncomputable def out0 : List Frame := []
theorem check0 : run base page0 [initial] = some out0 := by decide +kernel

noncomputable def pages : List (List Op) := [page0]
theorem certified : Certified base pages :=
  ⟨by decide +kernel, .more check0 (.nil)⟩
end Heavy.AllLow.R_858
namespace Heavy.AllLow.R_859
set_option maxHeartbeats 6000000
set_option maxRecDepth 16384
noncomputable def base : List Nat := [10880,17984,24624,41728,52224,61440]

noncomputable def page0 : List Op := [
  .pay ⟨47,[0,0,0,0,1,1,7,7,7,14,7,7,11,26,19,18],14,33,[]⟩
]
noncomputable def out0 : List Frame := []
theorem check0 : run base page0 [initial] = some out0 := by decide +kernel

noncomputable def pages : List (List Op) := [page0]
theorem certified : Certified base pages :=
  ⟨by decide +kernel, .more check0 (.nil)⟩
end Heavy.AllLow.R_859
namespace Heavy.AllLow.R_860
set_option maxHeartbeats 6000000
set_option maxRecDepth 16384
noncomputable def base : List Nat := [10880,17984,37056,41728,52224,61440]

noncomputable def page0 : List Op := [
  .pay ⟨58,[0,0,0,0,0,0,11,14,11,22,11,11,11,22,19,22],14,44,[]⟩
]
noncomputable def out0 : List Frame := []
theorem check0 : run base page0 [initial] = some out0 := by decide +kernel

noncomputable def pages : List (List Op) := [page0]
theorem certified : Certified base pages :=
  ⟨by decide +kernel, .more check0 (.nil)⟩
end Heavy.AllLow.R_860
namespace Heavy.AllLow.R_861
set_option maxHeartbeats 6000000
set_option maxRecDepth 16384
noncomputable def base : List Nat := [10880,19712,21056,36352,49536,61440]

noncomputable def page0 : List Op := [
  .pay ⟨59,[0,0,0,0,0,0,2,11,11,22,20,22,13,11,22,20],15,44,[]⟩
]
noncomputable def out0 : List Frame := []
theorem check0 : run base page0 [initial] = some out0 := by decide +kernel

noncomputable def pages : List (List Op) := [page0]
theorem certified : Certified base pages :=
  ⟨by decide +kernel, .more check0 (.nil)⟩
end Heavy.AllLow.R_861
namespace Heavy.AllLow.R_862
set_option maxHeartbeats 6000000
set_option maxRecDepth 16384
noncomputable def base : List Nat := [10880,20864,33984,41728,52224,61440]

noncomputable def page0 : List Op := [
  .pay ⟨9,[0,0,0,0,0,0,2,3,2,3,2,1,2,3,2,4],2,7,[]⟩
]
noncomputable def out0 : List Frame := []
theorem check0 : run base page0 [initial] = some out0 := by decide +kernel

noncomputable def pages : List (List Op) := [page0]
theorem certified : Certified base pages :=
  ⟨by decide +kernel, .more check0 (.nil)⟩
end Heavy.AllLow.R_862
namespace Heavy.AllLow.R_863
set_option maxHeartbeats 6000000
set_option maxRecDepth 16384
noncomputable def base : List Nat := [10880,21056,33984,41728,52224,61440]

noncomputable def page0 : List Op := [
  .pay ⟨58,[0,0,0,0,0,0,11,14,11,22,11,11,11,22,19,22],14,44,[]⟩
]
noncomputable def out0 : List Frame := []
theorem check0 : run base page0 [initial] = some out0 := by decide +kernel

noncomputable def pages : List (List Op) := [page0]
theorem certified : Certified base pages :=
  ⟨by decide +kernel, .more check0 (.nil)⟩
end Heavy.AllLow.R_863
namespace Heavy.AllLow.R_864
set_option maxHeartbeats 6000000
set_option maxRecDepth 16384
noncomputable def base : List Nat := [10880,21056,34912,41728,52224,61440]

noncomputable def page0 : List Op := [
  .pay ⟨116,[0,0,0,0,0,12,31,6,31,37,6,24,31,49,37,49],30,86,[]⟩
]
noncomputable def out0 : List Frame := []
theorem check0 : run base page0 [initial] = some out0 := by decide +kernel

noncomputable def pages : List (List Op) := [page0]
theorem certified : Certified base pages :=
  ⟨by decide +kernel, .more check0 (.nil)⟩
end Heavy.AllLow.R_864
namespace Heavy.AllLow.R_865
set_option maxHeartbeats 6000000
set_option maxRecDepth 16384
noncomputable def base : List Nat := [10880,24656,34912,41728,52224,61440]

noncomputable def page0 : List Op := [
  .pay ⟨43,[0,0,0,0,6,6,6,6,0,6,6,12,13,19,19,19],12,31,[]⟩
]
noncomputable def out0 : List Frame := []
theorem check0 : run base page0 [initial] = some out0 := by decide +kernel

noncomputable def pages : List (List Op) := [page0]
theorem certified : Certified base pages :=
  ⟨by decide +kernel, .more check0 (.nil)⟩
end Heavy.AllLow.R_865
namespace Heavy.AllLow.R_866
set_option maxHeartbeats 6000000
set_option maxRecDepth 16384
noncomputable def base : List Nat := [10880,24672,33984,41728,52224,61440]

noncomputable def page0 : List Op := [
  .pay ⟨83,[0,0,0,0,0,10,21,21,21,21,32,21,0,31,21,32],20,63,[]⟩
]
noncomputable def out0 : List Frame := []
theorem check0 : run base page0 [initial] = some out0 := by decide +kernel

noncomputable def pages : List (List Op) := [page0]
theorem certified : Certified base pages :=
  ⟨by decide +kernel, .more check0 (.nil)⟩
end Heavy.AllLow.R_866
namespace Heavy.AllLow.R_867
set_option maxHeartbeats 6000000
set_option maxRecDepth 16384
noncomputable def base : List Nat := [10880,32920,32992,49920,52224,61440]

noncomputable def page0 : List Op := [
  .pay ⟨422,[0,0,0,27,27,27,27,146,84,92,84,92,84,92,168,222],108,314,[]⟩
]
noncomputable def out0 : List Frame := []
theorem check0 : run base page0 [initial] = some out0 := by decide +kernel

noncomputable def pages : List (List Op) := [page0]
theorem certified : Certified base pages :=
  ⟨by decide +kernel, .more check0 (.nil)⟩
end Heavy.AllLow.R_867
namespace Heavy.AllLow.R_868
set_option maxHeartbeats 6000000
set_option maxRecDepth 16384
noncomputable def base : List Nat := [10880,32976,32992,49920,52224,61440]

noncomputable def page0 : List Op := [
  .pay ⟨514,[0,0,0,0,27,27,54,169,105,115,105,115,105,115,210,264],135,379,[]⟩
]
noncomputable def out0 : List Frame := []
theorem check0 : run base page0 [initial] = some out0 := by decide +kernel

noncomputable def pages : List (List Op) := [page0]
theorem certified : Certified base pages :=
  ⟨by decide +kernel, .more check0 (.nil)⟩
end Heavy.AllLow.R_868
namespace Heavy.AllLow.R_869
set_option maxHeartbeats 6000000
set_option maxRecDepth 16384
noncomputable def base : List Nat := [10880,34912,37008,41728,52224,61440]

noncomputable def page0 : List Op := [
  .pay ⟨27,[0,0,0,0,7,3,3,7,7,7,4,7,7,7,4,14],6,21,[]⟩
]
noncomputable def out0 : List Frame := []
theorem check0 : run base page0 [initial] = some out0 := by decide +kernel

noncomputable def pages : List (List Op) := [page0]
theorem certified : Certified base pages :=
  ⟨by decide +kernel, .more check0 (.nil)⟩
end Heavy.AllLow.R_869
namespace Heavy.AllLow.R_870
set_option maxHeartbeats 6000000
set_option maxRecDepth 16384
noncomputable def base : List Nat := [11008,13440,19712,21056,36352,61440]

noncomputable def page0 : List Op := [
  .pay ⟨130,[0,0,0,0,0,0,12,38,25,31,44,44,56,44,31,25],30,100,[]⟩
]
noncomputable def out0 : List Frame := []
theorem check0 : run base page0 [initial] = some out0 := by decide +kernel

noncomputable def pages : List (List Op) := [page0]
theorem certified : Certified base pages :=
  ⟨by decide +kernel, .more check0 (.nil)⟩
end Heavy.AllLow.R_870
