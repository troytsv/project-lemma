module

public import Lemma040.Route

@[expose] public section

namespace Heavy.AllLow.R_217
set_option maxHeartbeats 6000000
set_option maxRecDepth 16384
noncomputable def base : List Nat := [6240,9536,35200,45568,52224,61440]

noncomputable def page0 : List Op := [
  .enter 32850,
  .enter 10257,
  .pay ⟨73,[10,6,0,0,16,6,20,6,14,0,14,26,21,25,21,27],16,57,[]⟩,
  .image [0,4,2,3,1,5,6,7,8,9,10,11,12,13,14,15] [10257],
  .image [2,1,0,3,4,5,6,7,8,9,10,11,12,13,14,15] [10243,10257],
  .image [0,1,3,2,4,5,6,7,8,9,10,11,12,13,14,15] [10246,10260],
  .enter 10288,
  .pay ⟨149,[0,18,0,0,30,30,32,18,32,0,32,48,39,53,39,57],30,119,[]⟩,
  .image [0,4,2,3,1,5,6,7,8,9,10,11,12,13,14,15] [10288],
  .bundle [10768,10258,10384,10754,26640,10370,26626] 10768 ⟨17,[0,3,0,0,3,2,5,3,3,3,3,5,5,6,3,6],3,14,[]⟩,
  .enter 33828,
  .bundle [32841,32961,32968,32837,32844] 32841 ⟨94,[12,12,13,12,12,13,24,23,23,12,23,33,24,24,22,34],0,82,[]⟩,
  .enter 33057,
  .pay ⟨17,[2,2,2,0,2,4,4,2,4,2,4,4,5,5,3,7],2,13,[]⟩,
  .image [3,1,2,0,4,5,6,7,8,9,10,11,12,13,14,15] [33057],
  .enter 5250,
  .pay ⟨289,[0,58,29,0,0,43,72,58,58,14,87,80,94,72,66,109],50,239,[]⟩,
  .image [0,4,2,3,1,5,6,7,8,9,10,11,12,13,14,15] [5250],
  .bundle [33345,49217] 33345 ⟨12,[2,2,2,0,2,3,4,2,3,2,3,3,3,3,2,4],0,10,[]⟩,
  .image [3,1,2,0,4,5,6,7,8,9,10,11,12,13,14,15] [33345,49217],
  .enter 32842,
  .pay ⟨84,[0,18,9,9,9,14,24,18,19,9,19,26,20,22,15,33],9,66,[]⟩,
  .image [0,4,2,3,1,5,6,7,8,9,10,11,12,13,14,15] [32842],
  .image [3,1,2,0,4,5,6,7,8,9,10,11,12,13,14,15] [32842,32856],
  .pay ⟨46,[0,6,6,0,6,9,12,6,9,6,12,12,13,13,7,19],9,40,[]⟩,
  .image [2,1,0,3,4,5,6,7,8,9,10,11,12,13,14,15] [33828],
  .image [0,1,3,2,4,5,6,7,8,9,10,11,12,13,14,15] [33828],
  .bundle [32837,32961,32964,6209,6212,10305,10308,32968,5312,9408,32841,32844] 32837 ⟨22,[3,3,3,3,3,3,6,5,5,3,5,7,6,6,5,8],0,19,[]⟩,
  .enter 5264,
  .pay ⟨56,[0,0,0,0,9,5,14,9,9,3,18,20,17,15,18,21],12,44,[]⟩,
  .image [0,4,2,3,1,5,6,7,8,9,10,11,12,13,14,15] [5264],
  .enter 33060,
  .pay ⟨11,[0,1,2,0,1,2,3,1,3,1,2,3,3,3,2,5],2,9,[]⟩,
  .image [2,1,0,3,4,5,6,7,8,9,10,11,12,13,14,15] [33060],
  .image [0,1,3,2,4,5,6,7,8,9,10,11,12,13,14,15] [33060],
  .bundle [33568,33376] 33568 ⟨136,[0,0,0,0,0,23,46,11,34,23,23,34,46,46,23,57],33,103,[]⟩,
  .enter 34336,
  .pay ⟨869,[0,88,0,0,88,197,299,132,146,197,213,197,260,211,65,394],176,707,[17088]⟩,
  .enter 33184,
  .pay ⟨76,[0,8,0,0,8,17,27,17,19,2,12,17,23,18,14,33],16,62,[17088]⟩,
  .bundle [33952,50208,5440,20672] 5440 ⟨75,[0,8,0,0,8,16,24,16,16,2,16,16,19,19,17,35],16,59,[]⟩,
  .enter 32872,
  .pay ⟨461,[0,30,0,102,30,102,158,60,86,30,86,120,105,131,135,195],78,383,[]⟩,
  .image [0,1,3,2,4,5,6,7,8,9,10,11,12,13,14,15] [32872],
  .image [2,1,0,3,4,5,6,7,8,9,10,11,12,13,14,15] [32868],
  .enter 41000,
  .pay ⟨370,[0,51,0,21,51,65,109,51,65,51,65,101,95,131,51,153],87,313,[]⟩,
  .image [0,1,3,2,4,5,6,7,8,9,10,11,12,13,14,15] [41000],
  .image [2,1,0,3,4,5,6,7,8,9,10,11,12,13,14,15] [40996],
  .enter 33072,
  .pay ⟨4,[0,0,0,0,1,1,1,0,1,0,1,1,1,1,1,2],1,3,[]⟩,
  .image [0,4,2,3,1,5,6,7,8,9,10,11,12,13,14,15] [33072],
  .bundle [33840,33826] 33840 ⟨619,[0,86,0,0,86,65,179,21,114,47,181,216,159,145,135,268],172,494,[]⟩,
  .enter 17088,
  .pay ⟨1231,[0,135,0,0,135,79,484,237,237,237,201,280,388,309,273,477],270,1033,[]⟩,
  .enter 17216,
  .pay ⟨380,[0,0,0,0,0,53,122,30,99,69,69,83,122,138,69,168],90,290,[]⟩
]
noncomputable def out0 : List Frame := [⟨[32850],[],[17088,33840,33826,33058,33072,40993,40996,41000,32865,32868,32872,33952,50208,5440,20672,33184,34336,33568,33376,33064,33057,33060,5250,5264,32837,32961,32964,6209,6212,10305,10308,32968,5312,9408,32841,32844,33832,33825,33828,10768,10258,10384,10754,26640,10370,26626,10274,10288,10250,10264,10246,10260,10243,10257],[17216]⟩,⟨[],[],[],[32850]⟩]
theorem check0 : run base page0 [initial] = some out0 := by decide +kernel

noncomputable def page1 : List Op := [
  .enter 32835,
  .enter 33352,
  .pay ⟨203,[11,22,0,44,11,39,70,28,37,44,37,50,44,59,33,88],28,169,[]⟩,
  .image [0,1,3,2,4,5,6,7,8,9,10,11,12,13,14,15] [33352],
  .enter 5378,
  .pay ⟨393,[40,101,40,40,40,54,94,47,108,43,108,108,137,83,87,130],21,365,[]⟩,
  .bundle [32852,32856] 32852 ⟨20,[3,3,3,3,3,3,6,4,4,3,4,5,6,6,4,7],0,18,[]⟩,
  .enter 20738,
  .pay ⟨285,[30,60,30,30,30,44,74,82,82,30,52,82,85,77,63,93],6,249,[]⟩,
  .pay ⟨304,[21,42,0,0,21,33,100,33,58,21,58,87,84,88,63,126],87,268,[]⟩,
  .image [0,4,2,3,1,5,6,7,8,9,10,11,12,13,14,15] [32835],
  .image [2,1,0,3,4,5,6,7,8,9,10,11,12,13,14,15] [32835,32849],
  .image [0,1,3,2,4,5,6,7,8,9,10,11,12,13,14,15] [32838,32852],
  .enter 33352,
  .pay ⟨310,[0,15,0,57,15,49,97,30,63,57,63,85,79,87,60,132],66,274,[]⟩,
  .image [0,1,3,2,4,5,6,7,8,9,10,11,12,13,14,15] [33352],
  .image [2,1,0,3,4,5,6,7,8,9,10,11,12,13,14,15] [33348],
  .pay ⟨293,[0,22,0,0,22,19,82,22,63,19,63,96,96,85,80,121],90,244,[]⟩,
  .image [1,0,2,3,4,5,6,7,8,9,10,11,12,13,14,15] [32850],
  .image [0,1,2,4,3,5,6,7,8,9,10,11,12,13,14,15] [32849,32850],
  .image [0,2,1,3,4,5,6,7,8,9,10,11,12,13,14,15] [32842,32850],
  .image [0,1,3,2,4,5,6,7,8,9,10,11,12,13,14,15] [32841,32842,32852],
  .image [0,2,1,3,4,5,6,7,8,9,10,11,12,13,14,15] [32837],
  .enter 5264,
  .pay ⟨56,[0,0,0,0,9,5,14,9,9,3,18,20,17,15,18,21],12,44,[]⟩,
  .image [0,1,2,4,3,5,6,7,8,9,10,11,12,13,14,15] [5264],
  .image [0,1,3,2,4,5,6,7,8,9,10,11,12,13,14,15] [5256],
  .image [0,2,1,3,4,5,6,7,8,9,10,11,12,13,14,15] [5252],
  .image [1,0,2,3,4,5,6,7,8,9,10,11,12,13,14,15] [5250],
  .enter 33345,
  .pay ⟨13,[3,0,0,0,0,1,4,0,3,3,3,4,4,3,3,6],3,10,[]⟩,
  .image [1,0,2,3,4,5,6,7,8,9,10,11,12,13,14,15] [33345],
  .image [0,2,1,3,4,5,6,7,8,9,10,11,12,13,14,15] [33346],
  .image [0,1,3,2,4,5,6,7,8,9,10,11,12,13,14,15] [33348],
  .image [0,1,2,4,3,5,6,7,8,9,10,11,12,13,14,15] [33352],
  .bundle [5760,5888] 5760 ⟨125,[0,0,0,0,0,17,26,24,33,24,33,41,41,33,24,48],27,98,[]⟩,
  .enter 5377,
  .pay ⟨199,[66,0,0,0,0,34,34,12,78,0,66,46,85,51,51,63],36,163,[]⟩,
  .image [1,0,2,3,4,5,6,7,8,9,10,11,12,13,14,15] [5377],
  .image [0,2,1,3,4,5,6,7,8,9,10,11,12,13,14,15] [5378],
  .image [0,1,3,2,4,5,6,7,8,9,10,11,12,13,14,15] [5380],
  .image [0,1,2,4,3,5,6,7,8,9,10,11,12,13,14,15] [5384],
  .enter 17184,
  .pay ⟨89,[0,0,0,0,0,23,23,5,28,23,23,28,23,23,23,28],15,74,[]⟩,
  .enter 5280,
  .pay ⟨86,[0,0,0,0,0,22,22,22,22,5,22,22,27,27,22,27],15,71,[]⟩,
  .enter 10768,
  .pay ⟨359,[0,0,0,0,114,48,78,36,66,114,66,150,83,149,71,107],60,299,[]⟩,
  .image [0,1,2,4,3,5,6,7,8,9,10,11,12,13,14,15] [10768],
  .image [0,1,3,2,4,5,6,7,8,9,10,11,12,13,14,15] [10760],
  .image [0,2,1,3,4,5,6,7,8,9,10,11,12,13,14,15] [10756],
  .image [1,0,2,3,4,5,6,7,8,9,10,11,12,13,14,15] [10754],
  .enter 10264,
  .bundle [10246,10243,10245] 10246 ⟨247,[33,33,33,33,33,37,58,42,54,33,57,70,82,78,57,90],0,214,[]⟩,
  .pay ⟨199,[0,0,0,27,27,24,45,18,39,0,39,69,61,76,55,73],54,163,[9376]⟩,
  .image [0,1,3,2,4,5,6,7,8,9,10,11,12,13,14,15] [10264],
  .image [0,2,1,3,4,5,6,7,8,9,10,11,12,13,14,15] [10260],
  .image [0,1,2,4,3,5,6,7,8,9,10,11,12,13,14,15] [10258,10260],
  .image [1,0,2,3,4,5,6,7,8,9,10,11,12,13,14,15] [10250,10258],
  .image [0,1,3,2,4,5,6,7,8,9,10,11,12,13,14,15] [10249,10250],
  .image [0,2,1,3,4,5,6,7,8,9,10,11,12,13,14,15] [10245],
  .enter 10384,
  .pay ⟨74,[0,0,0,0,21,5,17,21,12,0,12,26,26,33,21,21],15,59,[]⟩,
  .image [0,1,2,4,3,5,6,7,8,9,10,11,12,13,14,15] [10384],
  .image [0,1,3,2,4,5,6,7,8,9,10,11,12,13,14,15] [10376]
]
noncomputable def out1 : List Frame := [⟨[],[],[10243,10245,10246,10249,10257,10250,10252,10258,10260,10264,10753,10754,10756,10760,10768,5280,17184,5392,5384,5380,5378,5377,5760,5888,33360,33352,33348,33346,33345,5249,5250,5252,5256,5264,32835,32837,32838,32856,32844,32852,32841,32842,32849,32850],[10372,10376,10384]⟩]
theorem check1 : run base page1 out0 = some out1 := by decide +kernel

noncomputable def page2 : List Op := [
  .image [0,2,1,3,4,5,6,7,8,9,10,11,12,13,14,15] [10372],
  .image [1,0,2,3,4,5,6,7,8,9,10,11,12,13,14,15] [10370],
  .enter 10288,
  .pay ⟨199,[0,0,0,0,66,66,34,12,46,0,34,78,51,85,51,63],36,163,[]⟩,
  .image [0,1,2,4,3,5,6,7,8,9,10,11,12,13,14,15] [10288],
  .image [0,1,3,2,4,5,6,7,8,9,10,11,12,13,14,15] [10280],
  .image [0,2,1,3,4,5,6,7,8,9,10,11,12,13,14,15] [10276],
  .image [1,0,2,3,4,5,6,7,8,9,10,11,12,13,14,15] [10274],
  .enter 33058,
  .pay ⟨25,[0,6,0,0,0,6,6,0,6,0,6,6,7,7,7,13],6,19,[]⟩,
  .image [1,0,2,3,4,5,6,7,8,9,10,11,12,13,14,15] [33058],
  .image [0,2,1,3,4,5,6,7,8,9,10,11,12,13,14,15] [33058],
  .image [0,1,3,2,4,5,6,7,8,9,10,11,12,13,14,15] [33060],
  .image [0,1,2,4,3,5,6,7,8,9,10,11,12,13,14,15] [33064],
  .enter 17088,
  .pay ⟨170,[0,0,0,0,0,8,71,51,24,51,24,32,59,51,51,63],36,134,[]⟩,
  .bundle [32976,5312] 5312 ⟨13,[0,0,0,0,3,1,4,3,3,0,3,4,4,3,3,6],3,10,[]⟩,
  .image [0,1,2,4,3,5,6,7,8,9,10,11,12,13,14,15] [32976],
  .image [0,1,3,2,4,5,6,7,8,9,10,11,12,13,14,15] [32968],
  .image [0,2,1,3,4,5,6,7,8,9,10,11,12,13,14,15] [32964],
  .image [1,0,2,3,4,5,6,7,8,9,10,11,12,13,14,15] [32962],
  .bundle [33568,33376] 33568 ⟨136,[0,0,0,0,0,23,46,11,34,23,23,34,46,46,23,57],33,103,[]⟩,
  .enter 17216,
  .pay ⟨92,[0,0,0,0,0,11,26,6,21,15,15,23,32,30,21,42],24,74,[24736]⟩,
  .enter 10880,
  .pay ⟨101,[0,0,0,0,0,15,20,18,23,18,20,33,33,38,15,33],30,86,[]⟩,
  .enter 33472,
  .pay ⟨33,[0,0,0,0,0,5,12,12,7,12,7,8,8,7,3,15],6,27,[]⟩,
  .enter 10784,
  .pay ⟨128,[0,0,0,0,0,27,26,24,26,27,26,51,24,50,24,48],27,101,[]⟩,
  .enter 32866,
  .pay ⟨216,[0,39,0,0,0,39,64,20,45,0,43,56,57,64,75,95],57,177,[9376]⟩,
  .image [1,0,2,3,4,5,6,7,8,9,10,11,12,13,14,15] [32866],
  .image [0,2,1,3,4,5,6,7,8,9,10,11,12,13,14,15] [32866],
  .image [0,1,3,2,4,5,6,7,8,9,10,11,12,13,14,15] [32868],
  .image [0,1,2,4,3,5,6,7,8,9,10,11,12,13,14,15] [32872],
  .pay ⟨530,[0,0,0,0,0,71,124,44,97,0,141,176,159,168,176,220],186,432,[9376]⟩
]
noncomputable def out2 : List Frame := []
theorem check2 : run base page2 out1 = some out2 := by decide +kernel

noncomputable def pages : List (List Op) := [page0,page1,page2]
theorem certified : Certified base pages :=
  ⟨by decide +kernel, .more check0 (.more check1 (.more check2 (.nil)))⟩
end Heavy.AllLow.R_217
namespace Heavy.AllLow.R_218
set_option maxHeartbeats 6000000
set_option maxRecDepth 16384
noncomputable def base : List Nat := [6240,9536,37248,43520,52224,61440]

noncomputable def page0 : List Op := [
  .pay ⟨551,[0,0,0,0,0,65,137,24,96,123,123,188,161,195,123,270],144,407,[]⟩
]
noncomputable def out0 : List Frame := []
theorem check0 : run base page0 [initial] = some out0 := by decide +kernel

noncomputable def pages : List (List Op) := [page0]
theorem certified : Certified base pages :=
  ⟨by decide +kernel, .more check0 (.nil)⟩
end Heavy.AllLow.R_218
namespace Heavy.AllLow.R_219
set_option maxHeartbeats 6000000
set_option maxRecDepth 16384
noncomputable def base : List Nat := [6240,10624,13824,51712,52224,61440]

noncomputable def page0 : List Op := [
  .pay ⟨68,[0,0,0,0,0,8,8,8,8,13,13,31,21,21,23,23],16,52,[]⟩
]
noncomputable def out0 : List Frame := []
theorem check0 : run base page0 [initial] = some out0 := by decide +kernel

noncomputable def pages : List (List Op) := [page0]
theorem certified : Certified base pages :=
  ⟨by decide +kernel, .more check0 (.nil)⟩
end Heavy.AllLow.R_219
namespace Heavy.AllLow.R_220
set_option maxHeartbeats 6000000
set_option maxRecDepth 16384
noncomputable def base : List Nat := [6240,10624,29184,36352,52224,61440]

noncomputable def page0 : List Op := [
  .pay ⟨16,[0,0,0,0,0,2,2,2,2,3,5,7,5,5,5,5],4,12,[]⟩
]
noncomputable def out0 : List Frame := []
theorem check0 : run base page0 [initial] = some out0 := by decide +kernel

noncomputable def pages : List (List Op) := [page0]
theorem certified : Certified base pages :=
  ⟨by decide +kernel, .more check0 (.nil)⟩
end Heavy.AllLow.R_220
namespace Heavy.AllLow.R_221
set_option maxHeartbeats 6000000
set_option maxRecDepth 16384
noncomputable def base : List Nat := [6240,10880,29696,36352,51456,61440]

noncomputable def page0 : List Op := [
  .pay ⟨86,[0,0,0,0,0,8,8,0,0,27,27,35,35,27,27,27],24,62,[]⟩
]
noncomputable def out0 : List Frame := []
theorem check0 : run base page0 [initial] = some out0 := by decide +kernel

noncomputable def pages : List (List Op) := [page0]
theorem certified : Certified base pages :=
  ⟨by decide +kernel, .more check0 (.nil)⟩
end Heavy.AllLow.R_221
namespace Heavy.AllLow.R_222
set_option maxHeartbeats 6000000
set_option maxRecDepth 16384
noncomputable def base : List Nat := [6240,11392,21120,36352,51456,61440]

noncomputable def page0 : List Op := [
  .pay ⟨224,[0,0,0,0,0,52,52,43,52,43,52,104,69,26,69,78],51,173,[]⟩
]
noncomputable def out0 : List Frame := []
theorem check0 : run base page0 [initial] = some out0 := by decide +kernel

noncomputable def pages : List (List Op) := [page0]
theorem certified : Certified base pages :=
  ⟨by decide +kernel, .more check0 (.nil)⟩
end Heavy.AllLow.R_222
namespace Heavy.AllLow.R_223
set_option maxHeartbeats 6000000
set_option maxRecDepth 16384
noncomputable def base : List Nat := [6240,11520,37248,43520,52224,61440]

noncomputable def page0 : List Op := [
  .pay ⟨66,[0,0,0,0,0,8,8,8,17,8,17,25,25,17,17,25],16,50,[]⟩
]
noncomputable def out0 : List Frame := []
theorem check0 : run base page0 [initial] = some out0 := by decide +kernel

noncomputable def pages : List (List Op) := [page0]
theorem certified : Certified base pages :=
  ⟨by decide +kernel, .more check0 (.nil)⟩
end Heavy.AllLow.R_223
namespace Heavy.AllLow.R_224
set_option maxHeartbeats 6000000
set_option maxRecDepth 16384
noncomputable def base : List Nat := [6240,13568,35200,43520,52224,61440]

noncomputable def page0 : List Op := [
  .pay ⟨147,[0,0,0,0,0,19,19,1,36,19,35,55,54,54,35,55],38,109,[]⟩
]
noncomputable def out0 : List Frame := []
theorem check0 : run base page0 [initial] = some out0 := by decide +kernel

noncomputable def pages : List (List Op) := [page0]
theorem certified : Certified base pages :=
  ⟨by decide +kernel, .more check0 (.nil)⟩
end Heavy.AllLow.R_224
namespace Heavy.AllLow.R_225
set_option maxHeartbeats 6000000
set_option maxRecDepth 16384
noncomputable def base : List Nat := [6240,17728,36352,37248,59392,61440]

noncomputable def page0 : List Op := [
  .pay ⟨37,[0,0,0,0,0,8,11,3,6,3,6,11,11,11,14,17],9,28,[]⟩
]
noncomputable def out0 : List Frame := []
theorem check0 : run base page0 [initial] = some out0 := by decide +kernel

noncomputable def pages : List (List Op) := [page0]
theorem certified : Certified base pages :=
  ⟨by decide +kernel, .more check0 (.nil)⟩
end Heavy.AllLow.R_225
namespace Heavy.AllLow.R_226
set_option maxHeartbeats 6000000
set_option maxRecDepth 16384
noncomputable def base : List Nat := [6240,24896,35200,43520,52224,61440]

noncomputable def page0 : List Op := [
  .pay ⟨215,[0,0,0,0,0,29,61,19,32,48,48,96,29,61,61,96],58,157,[]⟩
]
noncomputable def out0 : List Frame := []
theorem check0 : run base page0 [initial] = some out0 := by decide +kernel

noncomputable def pages : List (List Op) := [page0]
theorem certified : Certified base pages :=
  ⟨by decide +kernel, .more check0 (.nil)⟩
end Heavy.AllLow.R_226
namespace Heavy.AllLow.R_227
set_option maxHeartbeats 6000000
set_option maxRecDepth 16384
noncomputable def base : List Nat := [6240,32856,36352,37248,59392,61440]

noncomputable def page0 : List Op := [
  .pay ⟨74,[0,0,0,6,6,19,25,6,6,6,6,25,25,19,19,37],18,56,[]⟩
]
noncomputable def out0 : List Frame := []
theorem check0 : run base page0 [initial] = some out0 := by decide +kernel

noncomputable def pages : List (List Op) := [page0]
theorem certified : Certified base pages :=
  ⟨by decide +kernel, .more check0 (.nil)⟩
end Heavy.AllLow.R_227
namespace Heavy.AllLow.R_228
set_option maxHeartbeats 6000000
set_option maxRecDepth 16384
noncomputable def base : List Nat := [6240,32856,37248,43520,52224,61440]

noncomputable def page0 : List Op := [
  .pay ⟨119,[0,0,0,10,10,23,33,10,10,23,23,46,33,23,23,66],30,89,[]⟩
]
noncomputable def out0 : List Frame := []
theorem check0 : run base page0 [initial] = some out0 := by decide +kernel

noncomputable def pages : List (List Op) := [page0]
theorem certified : Certified base pages :=
  ⟨by decide +kernel, .more check0 (.nil)⟩
end Heavy.AllLow.R_228
namespace Heavy.AllLow.R_229
set_option maxHeartbeats 6000000
set_option maxRecDepth 16384
noncomputable def base : List Nat := [6240,33184,33216,43520,52224,61440]

noncomputable def page0 : List Op := [
  .pay ⟨82,[0,0,0,0,0,17,17,17,17,14,14,31,17,14,14,45],20,62,[]⟩
]
noncomputable def out0 : List Frame := []
theorem check0 : run base page0 [initial] = some out0 := by decide +kernel

noncomputable def pages : List (List Op) := [page0]
theorem certified : Certified base pages :=
  ⟨by decide +kernel, .more check0 (.nil)⟩
end Heavy.AllLow.R_229
namespace Heavy.AllLow.R_230
set_option maxHeartbeats 6000000
set_option maxRecDepth 16384
noncomputable def base : List Nat := [6280,35584,36912,41152,52224,61440]

noncomputable def page0 : List Op := [
  .enter 32782,
  .bundle [32929,32809,32913,32793] 32929 ⟨305,[39,39,39,78,49,49,39,78,52,52,39,91,97,87,87,110],0,266,[]⟩,
  .enter 33153,
  .pay ⟨28,[3,3,3,4,3,3,3,7,6,3,3,7,10,9,9,12],3,22,[]⟩,
  .image [0,1,2,3,4,5,6,7,9,8,10,11,12,13,14,15] [33153],
  .enter 33289,
  .pay ⟨227,[27,27,27,56,36,36,48,50,27,54,27,56,65,75,54,90],6,194,[]⟩,
  .image [0,1,2,3,4,5,6,7,9,8,10,11,12,13,14,15] [33289],
  .pay ⟨126,[0,19,19,24,15,15,19,24,15,15,19,39,39,38,38,57],15,100,[]⟩,
  .image [1,0,2,3,4,5,6,7,8,9,10,11,12,13,14,15] [32782],
  .image [0,2,1,3,4,5,6,7,8,9,10,11,12,13,14,15] [32781],
  .enter 5696,
  .pay ⟨135,[0,0,0,25,13,13,25,26,9,33,25,34,50,37,37,59],26,109,[]⟩,
  .image [0,1,2,3,4,5,6,7,9,8,10,11,12,13,14,15] [5696],
  .enter 17056,
  .pay ⟨96,[0,0,0,11,9,20,20,31,9,20,4,24,30,30,25,43],22,74,[]⟩,
  .image [0,1,2,3,4,5,6,7,9,8,10,11,12,13,14,15] [17056],
  .image [0,1,2,3,5,4,6,7,8,9,10,11,12,13,14,15] [16800,17056],
  .enter 10274,
  .enter 10260,
  .pay ⟨1413,[0,180,180,210,187,187,77,257,150,150,150,510,436,476,399,603],240,1173,[6209]⟩,
  .image [2,1,0,3,4,5,6,7,8,9,10,11,12,13,14,15] [10260],
  .enter 6212,
  .pay ⟨702,[0,87,96,96,43,130,107,107,72,72,72,264,235,194,168,294],129,573,[]⟩,
  .image [2,1,0,3,4,5,6,7,8,9,10,11,12,13,14,15] [6212],
  .enter 32812,
  .pay ⟨120,[13,13,15,28,15,29,15,29,16,16,26,42,30,30,28,46],5,102,[32899]⟩,
  .image [2,1,0,3,4,5,6,7,8,9,10,11,12,13,14,15] [32812],
  .enter 32842,
  .pay ⟨72,[0,11,0,22,11,11,11,22,7,7,11,29,22,11,11,29],10,62,[34821]⟩,
  .bundle [10320,6224] 10320 ⟨84,[0,13,0,13,13,13,13,13,10,10,9,32,26,26,22,32],13,71,[34821]⟩,
  .enter 32929,
  .pay ⟨364,[39,52,1,52,40,91,40,91,39,39,39,129,92,92,79,157],63,300,[]⟩,
  .image [2,1,0,3,4,5,6,7,8,9,10,11,12,13,14,15] [32929],
  .bundle [32902,32899,34821] 32902 ⟨14,[2,3,2,2,2,3,2,4,2,2,3,5,4,3,3,5],0,12,[]⟩,
  .enter 32794,
  .pay ⟨90,[0,17,0,17,17,17,17,17,9,9,7,33,23,23,13,39],17,79,[]⟩,
  .pay ⟨251,[0,34,0,34,11,45,11,45,22,22,36,92,80,80,71,115],68,205,[18512]⟩,
  .image [0,1,2,3,5,4,6,7,8,9,10,11,12,13,14,15] [10274],
  .image [1,0,2,3,4,5,6,7,8,9,10,11,12,13,14,15] [10258,10274],
  .image [0,2,1,3,4,5,6,7,8,9,10,11,12,13,14,15] [10258,10274],
  .enter 32810,
  .enter 32901,
  .pay ⟨89,[13,13,13,13,14,14,13,26,13,13,13,26,24,23,23,37],0,76,[]⟩,
  .pay ⟨27,[0,3,0,5,3,6,3,5,3,3,3,8,9,7,7,13],6,21,[]⟩,
  .image [0,1,2,3,5,4,6,7,8,9,10,11,12,13,14,15] [32810],
  .image [1,0,2,3,4,5,6,7,8,9,10,11,12,13,14,15] [32794,32810],
  .image [0,2,1,3,4,5,6,7,8,9,10,11,12,13,14,15] [32794,32810],
  .enter 33292,
  .enter 32899,
  .pay ⟨85,[12,12,18,18,12,12,12,24,12,18,12,24,31,19,19,31],0,73,[]⟩,
  .pay ⟨27,[0,0,3,5,3,3,3,5,3,6,3,8,9,7,7,13],6,21,[]⟩,
  .image [0,1,2,3,4,5,6,7,9,8,10,11,12,13,14,15] [33292],
  .image [0,2,1,3,4,5,6,7,8,9,10,11,12,13,14,15] [33036,33292],
  .image [1,0,2,3,4,5,6,7,8,9,10,11,12,13,14,15] [33034,33290],
  .enter 10288,
  .pay ⟨138,[0,0,0,15,34,34,10,25,15,15,0,49,49,44,34,59],30,108,[]⟩,
  .enter 10320,
  .pay ⟨296,[0,0,0,32,45,30,66,83,30,30,36,98,83,87,57,138],81,236,[]⟩,
  .image [0,1,2,3,5,4,6,7,8,9,10,11,12,13,14,15] [10320],
  .enter 32844,
  .pay ⟨122,[0,0,18,21,12,12,21,24,12,12,21,36,41,29,29,62],27,98,[32899]⟩
]
noncomputable def out0 : List Frame := [⟨[],[],[10336,10320,10288,33033,33289,33034,33290,33036,33292,32796,32812,32793,32809,32794,32810,10260,10276,10257,10273,10258,10274,16784,17040,16800,17056,5440,5696,32779,32781,32782],[32844]⟩]
theorem check0 : run base page0 [initial] = some out0 := by decide +kernel

noncomputable def page1 : List Op := [
  .image [0,2,1,3,4,5,6,7,8,9,10,11,12,13,14,15] [32844],
  .image [1,0,2,3,4,5,6,7,8,9,10,11,12,13,14,15] [32842],
  .enter 10512,
  .pay ⟨285,[0,0,0,29,57,42,29,58,57,42,29,100,98,71,56,127],72,227,[]⟩,
  .image [0,1,2,3,4,5,6,7,9,8,10,11,12,13,14,15] [10512],
  .image [0,1,2,3,5,4,6,7,8,9,10,11,12,13,14,15] [10512,10768],
  .bundle [32902,32899,32901] 32902 ⟨19,[3,3,3,3,3,3,3,6,3,3,3,6,7,4,4,7],0,16,[]⟩,
  .pay ⟨154,[0,0,0,18,9,9,9,27,12,12,18,48,61,43,52,82],54,118,[]⟩
]
noncomputable def out1 : List Frame := []
theorem check1 : run base page1 out0 = some out1 := by decide +kernel

noncomputable def pages : List (List Op) := [page0,page1]
theorem certified : Certified base pages :=
  ⟨by decide +kernel, .more check0 (.more check1 (.nil))⟩
end Heavy.AllLow.R_230
namespace Heavy.AllLow.R_231
set_option maxHeartbeats 6000000
set_option maxRecDepth 16384
noncomputable def base : List Nat := [6288,36096,36352,36960,57472,61440]

noncomputable def page0 : List Op := [
  .pay ⟨178,[0,0,0,0,50,15,15,50,9,9,18,68,65,50,50,83],45,133,[]⟩
]
noncomputable def out0 : List Frame := []
theorem check0 : run base page0 [initial] = some out0 := by decide +kernel

noncomputable def pages : List (List Op) := [page0]
theorem certified : Certified base pages :=
  ⟨by decide +kernel, .more check0 (.nil)⟩
end Heavy.AllLow.R_231
namespace Heavy.AllLow.R_232
set_option maxHeartbeats 6000000
set_option maxRecDepth 16384
noncomputable def base : List Nat := [6304,9408,13568,43520,52224,61440]

noncomputable def page0 : List Op := [
  .pay ⟨172,[0,0,0,0,0,21,14,35,37,21,51,58,58,72,37,58],42,130,[]⟩
]
noncomputable def out0 : List Frame := []
theorem check0 : run base page0 [initial] = some out0 := by decide +kernel

noncomputable def pages : List (List Op) := [page0]
theorem certified : Certified base pages :=
  ⟨by decide +kernel, .more check0 (.nil)⟩
end Heavy.AllLow.R_232
