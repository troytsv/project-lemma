module

public import Lemma040.Route

@[expose] public section

namespace Heavy.AllLow.R_300
set_option maxHeartbeats 6000000
set_option maxRecDepth 16384
noncomputable def base : List Nat := [6464,10288,41344,51712,52224,61440]

noncomputable def page0 : List Op := [
  .pay ⟨7,[0,0,0,0,1,1,1,0,1,0,1,2,3,3,3,3],2,5,[]⟩
]
noncomputable def out0 : List Frame := []
theorem check0 : run base page0 [initial] = some out0 := by decide +kernel

noncomputable def pages : List (List Op) := [page0]
theorem certified : Certified base pages :=
  ⟨by decide +kernel, .more check0 (.nil)⟩
end Heavy.AllLow.R_300
namespace Heavy.AllLow.R_301
set_option maxHeartbeats 6000000
set_option maxRecDepth 16384
noncomputable def base : List Nat := [6464,10624,18176,45568,52224,61440]

noncomputable def page0 : List Op := [
  .pay ⟨82,[0,0,0,0,0,0,7,7,34,20,27,14,27,27,27,27],21,61,[]⟩
]
noncomputable def out0 : List Frame := []
theorem check0 : run base page0 [initial] = some out0 := by decide +kernel

noncomputable def pages : List (List Op) := [page0]
theorem certified : Certified base pages :=
  ⟨by decide +kernel, .more check0 (.nil)⟩
end Heavy.AllLow.R_301
namespace Heavy.AllLow.R_302
set_option maxHeartbeats 6000000
set_option maxRecDepth 16384
noncomputable def base : List Nat := [6464,10624,18976,45568,52224,61440]

noncomputable def page0 : List Op := [
  .pay ⟨12,[0,0,0,0,0,3,1,1,2,3,1,5,4,4,4,4],3,9,[]⟩
]
noncomputable def out0 : List Frame := []
theorem check0 : run base page0 [initial] = some out0 := by decide +kernel

noncomputable def pages : List (List Op) := [page0]
theorem certified : Certified base pages :=
  ⟨by decide +kernel, .more check0 (.nil)⟩
end Heavy.AllLow.R_302
namespace Heavy.AllLow.R_303
set_option maxHeartbeats 6000000
set_option maxRecDepth 16384
noncomputable def base : List Nat := [6464,10624,33984,45568,52224,61440]

noncomputable def page0 : List Op := [
  .pay ⟨39,[0,0,0,0,0,0,10,10,10,0,10,10,10,10,10,20],9,30,[]⟩
]
noncomputable def out0 : List Frame := []
theorem check0 : run base page0 [initial] = some out0 := by decide +kernel

noncomputable def pages : List (List Op) := [page0]
theorem certified : Certified base pages :=
  ⟨by decide +kernel, .more check0 (.nil)⟩
end Heavy.AllLow.R_303
namespace Heavy.AllLow.R_304
set_option maxHeartbeats 6000000
set_option maxRecDepth 16384
noncomputable def base : List Nat := [6464,10624,34080,45568,52224,61440]

noncomputable def page0 : List Op := [
  .pay ⟨93,[0,0,0,0,0,3,17,17,37,0,20,34,30,30,30,33],26,67,[]⟩
]
noncomputable def out0 : List Frame := []
theorem check0 : run base page0 [initial] = some out0 := by decide +kernel

noncomputable def pages : List (List Op) := [page0]
theorem certified : Certified base pages :=
  ⟨by decide +kernel, .more check0 (.nil)⟩
end Heavy.AllLow.R_304
namespace Heavy.AllLow.R_305
set_option maxHeartbeats 6000000
set_option maxRecDepth 16384
noncomputable def base : List Nat := [6464,10624,34864,45568,52224,61440]

noncomputable def page0 : List Op := [
  .pay ⟨201,[0,0,0,0,18,18,34,34,68,0,34,86,61,61,61,79],54,147,[]⟩
]
noncomputable def out0 : List Frame := []
theorem check0 : run base page0 [initial] = some out0 := by decide +kernel

noncomputable def pages : List (List Op) := [page0]
theorem certified : Certified base pages :=
  ⟨by decide +kernel, .more check0 (.nil)⟩
end Heavy.AllLow.R_305
namespace Heavy.AllLow.R_306
set_option maxHeartbeats 6000000
set_option maxRecDepth 16384
noncomputable def base : List Nat := [6464,11776,17088,41344,52224,61440]

noncomputable def page0 : List Op := [
  .pay ⟨18,[0,0,0,0,0,0,5,5,5,5,5,5,5,5,5,5],3,15,[]⟩
]
noncomputable def out0 : List Frame := []
theorem check0 : run base page0 [initial] = some out0 := by decide +kernel

noncomputable def pages : List (List Op) := [page0]
theorem certified : Certified base pages :=
  ⟨by decide +kernel, .more check0 (.nil)⟩
end Heavy.AllLow.R_306
namespace Heavy.AllLow.R_307
set_option maxHeartbeats 6000000
set_option maxRecDepth 16384
noncomputable def base : List Nat := [6464,11776,17184,41344,52224,61440]

noncomputable def page0 : List Op := [
  .pay ⟨80,[0,0,0,0,0,15,13,5,20,15,23,28,20,20,30,35],17,63,[]⟩
]
noncomputable def out0 : List Frame := []
theorem check0 : run base page0 [initial] = some out0 := by decide +kernel

noncomputable def pages : List (List Op) := [page0]
theorem certified : Certified base pages :=
  ⟨by decide +kernel, .more check0 (.nil)⟩
end Heavy.AllLow.R_307
namespace Heavy.AllLow.R_308
set_option maxHeartbeats 6000000
set_option maxRecDepth 16384
noncomputable def base : List Nat := [6464,11776,24672,41344,52224,61440]

noncomputable def page0 : List Op := [
  .pay ⟨61,[0,0,0,0,0,9,13,9,13,21,21,25,10,24,15,15],12,49,[]⟩
]
noncomputable def out0 : List Frame := []
theorem check0 : run base page0 [initial] = some out0 := by decide +kernel

noncomputable def pages : List (List Op) := [page0]
theorem certified : Certified base pages :=
  ⟨by decide +kernel, .more check0 (.nil)⟩
end Heavy.AllLow.R_308
namespace Heavy.AllLow.R_309
set_option maxHeartbeats 6000000
set_option maxRecDepth 16384
noncomputable def base : List Nat := [6464,11776,33376,41344,52224,61440]

noncomputable def page0 : List Op := [
  .pay ⟨242,[0,0,0,0,0,45,47,15,62,45,84,86,47,60,84,105],51,191,[]⟩
]
noncomputable def out0 : List Frame := []
theorem check0 : run base page0 [initial] = some out0 := by decide +kernel

noncomputable def pages : List (List Op) := [page0]
theorem certified : Certified base pages :=
  ⟨by decide +kernel, .more check0 (.nil)⟩
end Heavy.AllLow.R_309
namespace Heavy.AllLow.R_310
set_option maxHeartbeats 6000000
set_option maxRecDepth 16384
noncomputable def base : List Nat := [6464,12928,27648,36352,49920,61440]

noncomputable def page0 : List Op := [
  .pay ⟨11,[0,0,0,0,0,0,3,2,3,3,3,4,3,3,3,3],2,9,[]⟩
]
noncomputable def out0 : List Frame := []
theorem check0 : run base page0 [initial] = some out0 := by decide +kernel

noncomputable def pages : List (List Op) := [page0]
theorem certified : Certified base pages :=
  ⟨by decide +kernel, .more check0 (.nil)⟩
end Heavy.AllLow.R_310
namespace Heavy.AllLow.R_311
set_option maxHeartbeats 6000000
set_option maxRecDepth 16384
noncomputable def base : List Nat := [6464,13440,18176,43520,52224,61440]

noncomputable def page0 : List Op := [
  .pay ⟨140,[0,0,0,0,0,0,27,35,31,31,39,39,43,47,39,47],27,113,[]⟩
]
noncomputable def out0 : List Frame := []
theorem check0 : run base page0 [initial] = some out0 := by decide +kernel

noncomputable def pages : List (List Op) := [page0]
theorem certified : Certified base pages :=
  ⟨by decide +kernel, .more check0 (.nil)⟩
end Heavy.AllLow.R_311
namespace Heavy.AllLow.R_312
set_option maxHeartbeats 6000000
set_option maxRecDepth 16384
noncomputable def base : List Nat := [6464,13440,34560,43520,52224,61440]

noncomputable def page0 : List Op := [
  .pay ⟨106,[0,0,0,0,0,0,22,12,22,21,27,28,34,33,27,48],24,82,[]⟩
]
noncomputable def out0 : List Frame := []
theorem check0 : run base page0 [initial] = some out0 := by decide +kernel

noncomputable def pages : List (List Op) := [page0]
theorem certified : Certified base pages :=
  ⟨by decide +kernel, .more check0 (.nil)⟩
end Heavy.AllLow.R_312
namespace Heavy.AllLow.R_313
set_option maxHeartbeats 6000000
set_option maxRecDepth 16384
noncomputable def base : List Nat := [6464,16608,41344,51712,52224,61440]

noncomputable def page0 : List Op := [
  .enter 16664,
  .enter 32850,
  .enter 10288,
  .pay ⟨965,[0,50,0,116,210,160,254,246,304,87,87,218,189,275,305,355],146,819,[]⟩,
  .enter 16646,
  .pay ⟨303,[21,52,52,52,52,59,78,59,85,38,38,76,64,64,107,100],0,265,[]⟩,
  .image [2,1,0,3,4,5,6,7,8,9,10,11,12,13,14,15] [16646],
  .enter 32844,
  .pay ⟨601,[0,87,87,111,111,103,190,103,174,63,63,126,126,126,205,213],48,490,[]⟩,
  .image [2,1,0,3,4,5,6,7,8,9,10,11,12,13,14,15] [32844],
  .enter 33060,
  .pay ⟨166,[19,24,24,24,29,38,41,33,45,24,24,48,32,32,54,58],0,147,[]⟩,
  .image [2,1,0,3,4,5,6,7,8,9,10,11,12,13,14,15] [33060],
  .pay ⟨698,[0,51,0,84,135,84,191,135,191,51,51,158,158,153,288,255],168,581,[]⟩,
  .image [0,1,2,4,3,5,6,7,8,9,10,11,12,13,14,15] [32850],
  .image [1,0,2,3,4,5,6,7,8,9,10,11,12,13,14,15] [32842,32850],
  .image [0,2,1,3,4,5,6,7,8,9,10,11,12,13,14,15] [32842,32850],
  .enter 10288,
  .pay ⟨1015,[0,0,0,136,210,210,284,266,284,77,77,228,219,275,355,355],166,849,[]⟩,
  .image [0,1,2,4,3,5,6,7,8,9,10,11,12,13,14,15] [10288],
  .enter 16646,
  .pay ⟨383,[42,54,54,54,54,86,86,86,108,54,54,108,81,81,125,147],0,329,[]⟩,
  .image [1,0,2,3,4,5,6,7,8,9,10,11,12,13,14,15] [16646],
  .image [0,2,1,3,4,5,6,7,8,9,10,11,12,13,14,15] [16645],
  .pay ⟨244,[0,0,0,33,33,33,55,54,76,21,21,64,49,48,102,90],66,199,[]⟩,
  .image [0,1,3,2,4,5,6,7,8,9,10,11,12,13,14,15] [16664],
  .image [0,2,1,3,4,5,6,7,8,9,10,11,12,13,14,15] [16660],
  .image [0,1,2,4,3,5,6,7,8,9,10,11,12,13,14,15] [16658,16660],
  .image [1,0,2,3,4,5,6,7,8,9,10,11,12,13,14,15] [16650,16658],
  .image [0,1,3,2,4,5,6,7,8,9,10,11,12,13,14,15] [16649,16650],
  .image [0,2,1,3,4,5,6,7,8,9,10,11,12,13,14,15] [16645],
  .enter 10288,
  .pay ⟨30,[0,0,0,0,4,4,8,7,8,0,4,8,8,11,11,11],7,23,[]⟩,
  .image [0,1,2,4,3,5,6,7,8,9,10,11,12,13,14,15] [10288],
  .image [0,1,3,2,4,5,6,7,8,9,10,11,12,13,14,15] [10280],
  .image [0,2,1,3,4,5,6,7,8,9,10,11,12,13,14,15] [10276],
  .image [1,0,2,3,4,5,6,7,8,9,10,11,12,13,14,15] [10274],
  .enter 5760,
  .pay ⟨187,[0,0,0,0,0,15,46,39,31,24,24,55,55,48,87,72],45,142,[]⟩,
  .enter 32856,
  .enter 9792,
  .pay ⟨706,[0,0,0,21,21,46,253,154,108,138,138,276,69,177,253,267],186,520,[]⟩,
  .enter 33058,
  .pay ⟨123,[16,22,16,17,17,22,33,22,28,17,17,34,28,34,46,41],0,107,[32837]⟩,
  .image [1,0,2,3,4,5,6,7,8,9,10,11,12,13,14,15] [33058],
  .image [0,2,1,3,4,5,6,7,8,9,10,11,12,13,14,15] [33058],
  .bundle [32838,32835,32837,34850,34852,34849] 32838 ⟨114,[14,14,14,14,14,16,30,27,28,14,14,28,28,39,41,39],3,97,[]⟩,
  .pay ⟨253,[0,0,0,33,33,28,79,46,51,18,18,54,69,69,100,105],69,202,[]⟩,
  .image [0,1,3,2,4,5,6,7,8,9,10,11,12,13,14,15] [32856],
  .image [0,2,1,3,4,5,6,7,8,9,10,11,12,13,14,15] [32852],
  .image [0,1,2,4,3,5,6,7,8,9,10,11,12,13,14,15] [32850,32852],
  .image [1,0,2,3,4,5,6,7,8,9,10,11,12,13,14,15] [32842,32850],
  .image [0,1,3,2,4,5,6,7,8,9,10,11,12,13,14,15] [32841,32842],
  .image [0,2,1,3,4,5,6,7,8,9,10,11,12,13,14,15] [32837],
  .enter 33072,
  .bundle [33352,37000] 33352 ⟨13,[0,0,0,3,0,1,4,4,3,3,0,3,3,3,4,6],3,10,[]⟩,
  .image [0,1,3,2,4,5,6,7,8,9,10,11,12,13,14,15] [33352,37000],
  .image [0,1,2,3,4,5,6,7,8,10,9,11,12,13,14,15] [33348,33352],
  .image [0,2,1,3,4,5,6,7,8,9,10,11,12,13,14,15] [33348,33860,36996],
  .image [1,0,2,3,4,5,6,7,8,9,10,11,12,13,14,15] [33346,33858,36994],
  .bundle [33058,33057,33060,33064] 33058 ⟨121,[14,14,14,14,14,28,28,28,35,15,15,30,28,28,37,44],7,101,[]⟩,
  .bundle [33872,37008] 37008 ⟨86,[0,0,0,0,15,15,26,15,20,0,15,20,20,15,30,39],21,65,[]⟩,
  .image [0,1,2,3,4,5,6,7,8,10,9,11,12,13,14,15] [33872],
  .enter 16674,
  .pay ⟨41,[4,7,4,4,4,11,9,8,12,5,5,11,9,8,14,14],3,35,[]⟩
]
noncomputable def out0 : List Frame := [⟨[33072],[],[33360,33872,37008,33058,33057,33060,33064,33345,33857,36993,33346,33858,36994,33860,33864,33348,36996,33352,37000,32835,32837,32838,32841,32849,32842,32844,32850,32852,32856,5760,10273,10274,10276,10280,10288,16643,16645,16646,16649,16657,16650,16652,16658,16660,16664],[16674]⟩,⟨[],[],[32835,32837,32838,32841,32849,32842,32844,32850,32852,32856,5760,10273,10274,10276,10280,10288,16643,16645,16646,16649,16657,16650,16652,16658,16660,16664],[33072]⟩]
theorem check0 : run base page0 [initial] = some out0 := by decide +kernel

noncomputable def page1 : List Op := [
  .image [1,0,2,3,4,5,6,7,8,9,10,11,12,13,14,15] [16674],
  .image [0,2,1,3,4,5,6,7,8,9,10,11,12,13,14,15] [16674],
  .image [0,1,3,2,4,5,6,7,8,9,10,11,12,13,14,15] [16676],
  .bundle [33153,33154,33156,33160] 33153 ⟨317,[33,33,33,33,33,55,68,91,79,48,48,109,61,51,103,114],36,263,[]⟩,
  .bundle [17168,20624] 20624 ⟨86,[0,0,0,0,15,15,20,15,26,15,0,20,20,15,39,30],21,65,[]⟩,
  .image [0,1,2,3,4,5,6,7,8,10,9,11,12,13,14,15] [17168],
  .enter 10384,
  .pay ⟨162,[0,0,0,0,43,43,35,43,43,7,7,49,35,43,49,57],27,135,[]⟩,
  .enter 10784,
  .pay ⟨81,[0,0,0,0,6,21,17,15,17,21,1,24,23,21,28,28],15,66,[]⟩,
  .image [0,1,2,3,4,5,6,7,8,10,9,11,12,13,14,15] [10784],
  .enter 36904,
  .pay ⟨66,[7,7,7,7,7,14,14,14,14,7,10,17,21,14,24,24],7,55,[17160]⟩,
  .image [0,1,3,2,4,5,6,7,8,9,10,11,12,13,14,15] [36904],
  .image [0,2,1,3,4,5,6,7,8,9,10,11,12,13,14,15] [36900],
  .image [1,0,2,3,4,5,6,7,8,9,10,11,12,13,14,15] [36898],
  .enter 32866,
  .pay ⟨348,[24,50,24,24,24,74,98,60,85,47,47,94,71,83,116,129],49,298,[]⟩,
  .image [1,0,2,3,4,5,6,7,8,9,10,11,12,13,14,15] [32866],
  .image [0,2,1,3,4,5,6,7,8,9,10,11,12,13,14,15] [32866],
  .image [0,1,3,2,4,5,6,7,8,9,10,11,12,13,14,15] [32868],
  .enter 17156,
  .pay ⟨2146,[0,0,276,0,21,225,508,450,559,348,246,622,457,399,963,738],624,1768,[]⟩,
  .image [0,2,1,3,4,5,6,7,8,9,10,11,12,13,14,15] [17156],
  .image [0,1,2,3,4,5,6,7,8,10,9,11,12,13,14,15] [17154,17156],
  .image [1,0,2,3,4,5,6,7,8,9,10,11,12,13,14,15] [17154,17666],
  .image [0,1,3,2,4,5,6,7,8,9,10,11,12,13,14,15] [17156,17668],
  .pay ⟨1609,[0,0,0,0,75,193,382,319,321,132,132,528,378,315,715,654],573,1300,[]⟩,
  .image [0,1,2,4,3,5,6,7,8,9,10,11,12,13,14,15] [33072],
  .image [0,1,3,2,4,5,6,7,8,9,10,11,12,13,14,15] [33064],
  .image [0,2,1,3,4,5,6,7,8,9,10,11,12,13,14,15] [33060],
  .image [1,0,2,3,4,5,6,7,8,9,10,11,12,13,14,15] [33058],
  .enter 9792,
  .pay ⟨169,[0,0,0,0,0,10,62,35,25,37,37,67,15,47,62,62],45,124,[]⟩,
  .pay ⟨145,[0,0,0,0,0,12,34,27,22,12,12,46,43,36,72,60],51,106,[]⟩
]
noncomputable def out1 : List Frame := []
theorem check1 : run base page1 out0 = some out1 := by decide +kernel

noncomputable def pages : List (List Op) := [page0,page1]
theorem certified : Certified base pages :=
  ⟨by decide +kernel, .more check0 (.more check1 (.nil))⟩
end Heavy.AllLow.R_313
namespace Heavy.AllLow.R_314
set_option maxHeartbeats 6000000
set_option maxRecDepth 16384
noncomputable def base : List Nat := [6464,16688,41344,51712,52224,61440]

noncomputable def page0 : List Op := [
  .pay ⟨43,[0,0,0,0,6,6,6,6,12,0,0,6,19,19,19,19],12,31,[]⟩
]
noncomputable def out0 : List Frame := []
theorem check0 : run base page0 [initial] = some out0 := by decide +kernel

noncomputable def pages : List (List Op) := [page0]
theorem certified : Certified base pages :=
  ⟨by decide +kernel, .more check0 (.nil)⟩
end Heavy.AllLow.R_314
namespace Heavy.AllLow.R_315
set_option maxHeartbeats 6000000
set_option maxRecDepth 16384
noncomputable def base : List Nat := [6464,16992,43520,49536,52224,61440]

noncomputable def page0 : List Op := [
  .pay ⟨73,[0,0,0,0,0,9,22,9,13,12,21,25,13,12,30,33],18,55,[]⟩
]
noncomputable def out0 : List Frame := []
theorem check0 : run base page0 [initial] = some out0 := by decide +kernel

noncomputable def pages : List (List Op) := [page0]
theorem certified : Certified base pages :=
  ⟨by decide +kernel, .more check0 (.nil)⟩
end Heavy.AllLow.R_315
namespace Heavy.AllLow.R_316
set_option maxHeartbeats 6000000
set_option maxRecDepth 16384
noncomputable def base : List Nat := [6464,19968,34560,38016,59392,61440]

noncomputable def page0 : List Op := [
  .pay ⟨114,[0,0,0,0,0,0,21,10,25,16,26,37,31,37,49,47],30,84,[]⟩
]
noncomputable def out0 : List Frame := []
theorem check0 : run base page0 [initial] = some out0 := by decide +kernel

noncomputable def pages : List (List Op) := [page0]
theorem certified : Certified base pages :=
  ⟨by decide +kernel, .more check0 (.nil)⟩
end Heavy.AllLow.R_316
namespace Heavy.AllLow.R_317
set_option maxHeartbeats 6000000
set_option maxRecDepth 16384
noncomputable def base : List Nat := [6464,21120,33984,34560,59392,61440]

noncomputable def page0 : List Op := [
  .pay ⟨73,[0,0,0,0,0,0,16,13,16,13,15,14,27,27,27,29],17,56,[]⟩
]
noncomputable def out0 : List Frame := []
theorem check0 : run base page0 [initial] = some out0 := by decide +kernel

noncomputable def pages : List (List Op) := [page0]
theorem certified : Certified base pages :=
  ⟨by decide +kernel, .more check0 (.nil)⟩
end Heavy.AllLow.R_317
namespace Heavy.AllLow.R_318
set_option maxHeartbeats 6000000
set_option maxRecDepth 16384
noncomputable def base : List Nat := [6464,24960,32992,43520,52224,61440]

noncomputable def page0 : List Op := [
  .pay ⟨245,[0,0,0,0,0,14,59,44,51,45,45,90,45,75,75,128],66,179,[]⟩
]
noncomputable def out0 : List Frame := []
theorem check0 : run base page0 [initial] = some out0 := by decide +kernel

noncomputable def pages : List (List Op) := [page0]
theorem certified : Certified base pages :=
  ⟨by decide +kernel, .more check0 (.nil)⟩
end Heavy.AllLow.R_318
namespace Heavy.AllLow.R_319
set_option maxHeartbeats 6000000
set_option maxRecDepth 16384
noncomputable def base : List Nat := [6464,24960,33072,43520,52224,61440]

noncomputable def page0 : List Op := [
  .pay ⟨40,[0,0,0,0,5,5,7,5,12,7,7,14,7,12,12,19],9,31,[]⟩
]
noncomputable def out0 : List Frame := []
theorem check0 : run base page0 [initial] = some out0 := by decide +kernel

noncomputable def pages : List (List Op) := [page0]
theorem certified : Certified base pages :=
  ⟨by decide +kernel, .more check0 (.nil)⟩
end Heavy.AllLow.R_319
namespace Heavy.AllLow.R_320
set_option maxHeartbeats 6000000
set_option maxRecDepth 16384
noncomputable def base : List Nat := [6464,24960,34560,43520,52224,61440]

noncomputable def page0 : List Op := [
  .pay ⟨304,[0,0,0,0,0,0,70,24,94,69,69,70,70,93,93,138],72,232,[]⟩
]
noncomputable def out0 : List Frame := []
theorem check0 : run base page0 [initial] = some out0 := by decide +kernel

noncomputable def pages : List (List Op) := [page0]
theorem certified : Certified base pages :=
  ⟨by decide +kernel, .more check0 (.nil)⟩
end Heavy.AllLow.R_320
namespace Heavy.AllLow.R_321
set_option maxHeartbeats 6000000
set_option maxRecDepth 16384
noncomputable def base : List Nat := [6464,32880,37248,43520,52224,61440]

noncomputable def page0 : List Op := [
  .pay ⟨95,[0,0,0,0,11,11,28,11,28,17,17,34,28,17,17,45],22,73,[]⟩
]
noncomputable def out0 : List Frame := []
theorem check0 : run base page0 [initial] = some out0 := by decide +kernel

noncomputable def pages : List (List Op) := [page0]
theorem certified : Certified base pages :=
  ⟨by decide +kernel, .more check0 (.nil)⟩
end Heavy.AllLow.R_321
namespace Heavy.AllLow.R_322
set_option maxHeartbeats 6000000
set_option maxRecDepth 16384
noncomputable def base : List Nat := [6464,32880,41344,51712,52224,61440]

noncomputable def page0 : List Op := [
  .pay ⟨164,[0,0,0,0,27,27,41,27,41,0,27,41,41,54,54,81],42,122,[]⟩
]
noncomputable def out0 : List Frame := []
theorem check0 : run base page0 [initial] = some out0 := by decide +kernel

noncomputable def pages : List (List Op) := [page0]
theorem certified : Certified base pages :=
  ⟨by decide +kernel, .more check0 (.nil)⟩
end Heavy.AllLow.R_322
namespace Heavy.AllLow.R_323
set_option maxHeartbeats 6000000
set_option maxRecDepth 16384
noncomputable def base : List Nat := [6464,32880,43520,49536,52224,61440]

noncomputable def page0 : List Op := [
  .pay ⟨8,[0,0,0,0,1,1,2,1,2,1,1,2,2,2,3,4],2,6,[]⟩
]
noncomputable def out0 : List Frame := []
theorem check0 : run base page0 [initial] = some out0 := by decide +kernel

noncomputable def pages : List (List Op) := [page0]
theorem certified : Certified base pages :=
  ⟨by decide +kernel, .more check0 (.nil)⟩
end Heavy.AllLow.R_323
namespace Heavy.AllLow.R_324
set_option maxHeartbeats 6000000
set_option maxRecDepth 16384
noncomputable def base : List Nat := [6464,33888,36352,37248,59392,61440]

noncomputable def page0 : List Op := [
  .pay ⟨12,[0,0,0,0,0,1,4,1,4,1,2,4,4,3,3,5],3,9,[]⟩
]
noncomputable def out0 : List Frame := []
theorem check0 : run base page0 [initial] = some out0 := by decide +kernel

noncomputable def pages : List (List Op) := [page0]
theorem certified : Certified base pages :=
  ⟨by decide +kernel, .more check0 (.nil)⟩
end Heavy.AllLow.R_324
namespace Heavy.AllLow.R_325
set_option maxHeartbeats 6000000
set_option maxRecDepth 16384
noncomputable def base : List Nat := [6528,7232,18048,34560,59392,61440]

noncomputable def page0 : List Op := [
  .pay ⟨18,[0,0,0,0,0,0,5,5,5,5,5,5,5,5,5,5],3,15,[]⟩
]
noncomputable def out0 : List Frame := []
theorem check0 : run base page0 [initial] = some out0 := by decide +kernel

noncomputable def pages : List (List Op) := [page0]
theorem certified : Certified base pages :=
  ⟨by decide +kernel, .more check0 (.nil)⟩
end Heavy.AllLow.R_325
namespace Heavy.AllLow.R_326
set_option maxHeartbeats 6000000
set_option maxRecDepth 16384
noncomputable def base : List Nat := [6528,7232,34432,34560,59392,61440]

noncomputable def page0 : List Op := [
  .pay ⟨30,[0,0,0,0,0,0,3,6,6,6,9,9,9,8,8,14],7,23,[]⟩
]
noncomputable def out0 : List Frame := []
theorem check0 : run base page0 [initial] = some out0 := by decide +kernel

noncomputable def pages : List (List Op) := [page0]
theorem certified : Certified base pages :=
  ⟨by decide +kernel, .more check0 (.nil)⟩
end Heavy.AllLow.R_326
namespace Heavy.AllLow.R_327
set_option maxHeartbeats 6000000
set_option maxRecDepth 16384
noncomputable def base : List Nat := [6528,7680,17088,34112,59392,61440]

noncomputable def page0 : List Op := [
  .pay ⟨18,[0,0,0,0,0,0,5,5,5,5,5,5,5,5,5,5],3,15,[]⟩
]
noncomputable def out0 : List Frame := []
theorem check0 : run base page0 [initial] = some out0 := by decide +kernel

noncomputable def pages : List (List Op) := [page0]
theorem certified : Certified base pages :=
  ⟨by decide +kernel, .more check0 (.nil)⟩
end Heavy.AllLow.R_327
namespace Heavy.AllLow.R_328
set_option maxHeartbeats 6000000
set_option maxRecDepth 16384
noncomputable def base : List Nat := [6528,7680,17184,34112,59392,61440]

noncomputable def page0 : List Op := [
  .pay ⟨58,[0,0,0,0,0,6,6,9,15,14,14,17,17,17,23,23],12,46,[]⟩
]
noncomputable def out0 : List Frame := []
theorem check0 : run base page0 [initial] = some out0 := by decide +kernel

noncomputable def pages : List (List Op) := [page0]
theorem certified : Certified base pages :=
  ⟨by decide +kernel, .more check0 (.nil)⟩
end Heavy.AllLow.R_328
namespace Heavy.AllLow.R_329
set_option maxHeartbeats 6000000
set_option maxRecDepth 16384
noncomputable def base : List Nat := [6528,7680,17696,34112,59392,61440]

noncomputable def page0 : List Op := [
  .pay ⟨54,[0,0,0,0,0,5,5,8,14,8,14,16,16,20,21,21],12,42,[]⟩
]
noncomputable def out0 : List Frame := []
theorem check0 : run base page0 [initial] = some out0 := by decide +kernel

noncomputable def pages : List (List Op) := [page0]
theorem certified : Certified base pages :=
  ⟨by decide +kernel, .more check0 (.nil)⟩
end Heavy.AllLow.R_329
namespace Heavy.AllLow.R_330
set_option maxHeartbeats 6000000
set_option maxRecDepth 16384
noncomputable def base : List Nat := [6528,7680,17728,36960,59392,61440]

noncomputable def page0 : List Op := [
  .pay ⟨206,[0,0,0,0,0,16,32,29,45,29,45,58,74,68,84,84],48,158,[]⟩
]
noncomputable def out0 : List Frame := []
theorem check0 : run base page0 [initial] = some out0 := by decide +kernel

noncomputable def pages : List (List Op) := [page0]
theorem certified : Certified base pages :=
  ⟨by decide +kernel, .more check0 (.nil)⟩
end Heavy.AllLow.R_330
namespace Heavy.AllLow.R_331
set_option maxHeartbeats 6000000
set_option maxRecDepth 16384
noncomputable def base : List Nat := [6528,7680,20560,34912,59392,61440]

noncomputable def page0 : List Op := [
  .pay ⟨74,[0,0,0,0,6,6,12,9,9,13,13,28,28,22,28,28],18,56,[]⟩
]
noncomputable def out0 : List Frame := []
theorem check0 : run base page0 [initial] = some out0 := by decide +kernel

noncomputable def pages : List (List Op) := [page0]
theorem certified : Certified base pages :=
  ⟨by decide +kernel, .more check0 (.nil)⟩
end Heavy.AllLow.R_331
namespace Heavy.AllLow.R_332
set_option maxHeartbeats 6000000
set_option maxRecDepth 16384
noncomputable def base : List Nat := [6528,7680,33440,34112,59392,61440]

noncomputable def page0 : List Op := [
  .pay ⟨52,[0,0,0,0,0,2,6,11,9,15,13,16,16,16,16,24],12,40,[]⟩
]
noncomputable def out0 : List Frame := []
theorem check0 : run base page0 [initial] = some out0 := by decide +kernel

noncomputable def pages : List (List Op) := [page0]
theorem certified : Certified base pages :=
  ⟨by decide +kernel, .more check0 (.nil)⟩
end Heavy.AllLow.R_332
namespace Heavy.AllLow.R_333
set_option maxHeartbeats 6000000
set_option maxRecDepth 16384
noncomputable def base : List Nat := [6528,7680,33472,34112,59392,61440]

noncomputable def page0 : List Op := [
  .pay ⟨50,[0,0,0,0,0,0,6,9,9,13,13,16,16,16,16,22],12,38,[]⟩
]
noncomputable def out0 : List Frame := []
theorem check0 : run base page0 [initial] = some out0 := by decide +kernel

noncomputable def pages : List (List Op) := [page0]
theorem certified : Certified base pages :=
  ⟨by decide +kernel, .more check0 (.nil)⟩
end Heavy.AllLow.R_333
namespace Heavy.AllLow.R_334
set_option maxHeartbeats 6000000
set_option maxRecDepth 16384
noncomputable def base : List Nat := [6528,7680,33568,34112,59392,61440]

noncomputable def page0 : List Op := [
  .pay ⟨80,[0,0,0,0,0,6,6,12,18,19,19,25,25,25,25,37],18,62,[]⟩
]
noncomputable def out0 : List Frame := []
theorem check0 : run base page0 [initial] = some out0 := by decide +kernel

noncomputable def pages : List (List Op) := [page0]
theorem certified : Certified base pages :=
  ⟨by decide +kernel, .more check0 (.nil)⟩
end Heavy.AllLow.R_334
namespace Heavy.AllLow.R_335
set_option maxHeartbeats 6000000
set_option maxRecDepth 16384
noncomputable def base : List Nat := [6528,7680,34064,36960,59392,61440]

noncomputable def page0 : List Op := [
  .pay ⟨76,[0,0,0,0,6,6,6,9,15,14,20,23,29,23,23,35],18,58,[]⟩
]
noncomputable def out0 : List Frame := []
theorem check0 : run base page0 [initial] = some out0 := by decide +kernel

noncomputable def pages : List (List Op) := [page0]
theorem certified : Certified base pages :=
  ⟨by decide +kernel, .more check0 (.nil)⟩
end Heavy.AllLow.R_335
namespace Heavy.AllLow.R_336
set_option maxHeartbeats 6000000
set_option maxRecDepth 16384
noncomputable def base : List Nat := [6528,7680,34912,36888,59392,61440]

noncomputable def page0 : List Op := [
  .pay ⟨74,[0,0,0,6,6,6,6,9,9,13,13,28,28,22,22,34],18,56,[]⟩
]
noncomputable def out0 : List Frame := []
theorem check0 : run base page0 [initial] = some out0 := by decide +kernel

noncomputable def pages : List (List Op) := [page0]
theorem certified : Certified base pages :=
  ⟨by decide +kernel, .more check0 (.nil)⟩
end Heavy.AllLow.R_336
namespace Heavy.AllLow.R_337
set_option maxHeartbeats 6000000
set_option maxRecDepth 16384
noncomputable def base : List Nat := [6528,8640,18048,34560,59392,61440]

noncomputable def page0 : List Op := [
  .pay ⟨106,[0,0,0,0,0,0,0,37,37,14,14,32,32,32,41,41],28,78,[]⟩
]
noncomputable def out0 : List Frame := []
theorem check0 : run base page0 [initial] = some out0 := by decide +kernel

noncomputable def pages : List (List Op) := [page0]
theorem certified : Certified base pages :=
  ⟨by decide +kernel, .more check0 (.nil)⟩
end Heavy.AllLow.R_337
namespace Heavy.AllLow.R_338
set_option maxHeartbeats 6000000
set_option maxRecDepth 16384
noncomputable def base : List Nat := [6528,8896,17728,38400,59392,61440]

noncomputable def page0 : List Op := [
  .pay ⟨18,[0,0,0,0,0,0,5,5,5,5,5,5,5,5,5,5],3,15,[]⟩
]
noncomputable def out0 : List Frame := []
theorem check0 : run base page0 [initial] = some out0 := by decide +kernel

noncomputable def pages : List (List Op) := [page0]
theorem certified : Certified base pages :=
  ⟨by decide +kernel, .more check0 (.nil)⟩
end Heavy.AllLow.R_338
namespace Heavy.AllLow.R_339
set_option maxHeartbeats 6000000
set_option maxRecDepth 16384
noncomputable def base : List Nat := [6528,8992,17728,38400,59392,61440]

noncomputable def page0 : List Op := [
  .pay ⟨38,[0,0,0,0,0,3,3,10,16,6,6,10,13,13,13,13],9,29,[]⟩
]
noncomputable def out0 : List Frame := []
theorem check0 : run base page0 [initial] = some out0 := by decide +kernel

noncomputable def pages : List (List Op) := [page0]
theorem certified : Certified base pages :=
  ⟨by decide +kernel, .more check0 (.nil)⟩
end Heavy.AllLow.R_339
namespace Heavy.AllLow.R_340
set_option maxHeartbeats 6000000
set_option maxRecDepth 16384
noncomputable def base : List Nat := [6528,9376,17728,38400,59392,61440]

noncomputable def page0 : List Op := [
  .pay ⟨56,[0,0,0,0,0,6,6,19,19,6,12,13,19,19,19,19],12,44,[]⟩
]
noncomputable def out0 : List Frame := []
theorem check0 : run base page0 [initial] = some out0 := by decide +kernel

noncomputable def pages : List (List Op) := [page0]
theorem certified : Certified base pages :=
  ⟨by decide +kernel, .more check0 (.nil)⟩
end Heavy.AllLow.R_340
namespace Heavy.AllLow.R_341
set_option maxHeartbeats 6000000
set_option maxRecDepth 16384
noncomputable def base : List Nat := [6528,9504,33216,43520,52224,61440]

noncomputable def page0 : List Op := [
  .pay ⟨5,[0,0,0,0,0,1,1,1,2,1,1,1,1,2,1,2],1,4,[]⟩
]
noncomputable def out0 : List Frame := []
theorem check0 : run base page0 [initial] = some out0 := by decide +kernel

noncomputable def pages : List (List Op) := [page0]
theorem certified : Certified base pages :=
  ⟨by decide +kernel, .more check0 (.nil)⟩
end Heavy.AllLow.R_341
namespace Heavy.AllLow.R_342
set_option maxHeartbeats 6000000
set_option maxRecDepth 16384
noncomputable def base : List Nat := [6528,9536,17088,43520,52224,61440]

noncomputable def page0 : List Op := [
  .pay ⟨18,[0,0,0,0,0,0,5,5,5,5,5,5,5,5,5,5],3,15,[]⟩
]
noncomputable def out0 : List Frame := []
theorem check0 : run base page0 [initial] = some out0 := by decide +kernel

noncomputable def pages : List (List Op) := [page0]
theorem certified : Certified base pages :=
  ⟨by decide +kernel, .more check0 (.nil)⟩
end Heavy.AllLow.R_342
namespace Heavy.AllLow.R_343
set_option maxHeartbeats 6000000
set_option maxRecDepth 16384
noncomputable def base : List Nat := [6528,9536,17184,43520,52224,61440]

noncomputable def page0 : List Op := [
  .pay ⟨97,[0,0,0,0,0,7,12,12,31,31,21,33,21,33,28,42],24,73,[]⟩
]
noncomputable def out0 : List Frame := []
theorem check0 : run base page0 [initial] = some out0 := by decide +kernel

noncomputable def pages : List (List Op) := [page0]
theorem certified : Certified base pages :=
  ⟨by decide +kernel, .more check0 (.nil)⟩
end Heavy.AllLow.R_343
namespace Heavy.AllLow.R_344
set_option maxHeartbeats 6000000
set_option maxRecDepth 16384
noncomputable def base : List Nat := [6528,9536,22016,36352,59392,61440]

noncomputable def page0 : List Op := [
  .pay ⟨10,[0,0,0,0,0,0,2,2,2,3,3,3,3,3,3,3],2,8,[]⟩
]
noncomputable def out0 : List Frame := []
theorem check0 : run base page0 [initial] = some out0 := by decide +kernel

noncomputable def pages : List (List Op) := [page0]
theorem certified : Certified base pages :=
  ⟨by decide +kernel, .more check0 (.nil)⟩
end Heavy.AllLow.R_344
namespace Heavy.AllLow.R_345
set_option maxHeartbeats 6000000
set_option maxRecDepth 16384
noncomputable def base : List Nat := [6528,9536,22016,43520,52224,61440]

noncomputable def page0 : List Op := [
  .pay ⟨34,[0,0,0,0,0,0,4,4,8,7,11,11,11,11,11,11],8,26,[]⟩
]
noncomputable def out0 : List Frame := []
theorem check0 : run base page0 [initial] = some out0 := by decide +kernel

noncomputable def pages : List (List Op) := [page0]
theorem certified : Certified base pages :=
  ⟨by decide +kernel, .more check0 (.nil)⟩
end Heavy.AllLow.R_345
