module

public import Lemma040.Route

@[expose] public section

namespace Heavy.AllLow.R_1021
set_option maxHeartbeats 6000000
set_option maxRecDepth 16384
noncomputable def base : List Nat := [17056,17728,36352,37248,59392,61440]

noncomputable def page0 : List Op := [
  .pay ⟨5,[0,0,0,0,0,1,1,1,1,1,1,1,1,2,2,2],1,4,[]⟩
]
noncomputable def out0 : List Frame := []
theorem check0 : run base page0 [initial] = some out0 := by decide +kernel

noncomputable def pages : List (List Op) := [page0]
theorem certified : Certified base pages :=
  ⟨by decide +kernel, .more check0 (.nil)⟩
end Heavy.AllLow.R_1021
namespace Heavy.AllLow.R_1022
set_option maxHeartbeats 6000000
set_option maxRecDepth 16384
noncomputable def base : List Nat := [17056,21760,33984,36352,59392,61440]

noncomputable def page0 : List Op := [
  .pay ⟨114,[0,0,0,0,0,26,9,35,26,26,35,26,26,26,52,35],27,87,[]⟩
]
noncomputable def out0 : List Frame := []
theorem check0 : run base page0 [initial] = some out0 := by decide +kernel

noncomputable def pages : List (List Op) := [page0]
theorem certified : Certified base pages :=
  ⟨by decide +kernel, .more check0 (.nil)⟩
end Heavy.AllLow.R_1022
namespace Heavy.AllLow.R_1023
set_option maxHeartbeats 6000000
set_option maxRecDepth 16384
noncomputable def base : List Nat := [17056,22592,25856,35200,36352,61440]

noncomputable def page0 : List Op := [
  .pay ⟨210,[0,0,0,0,0,35,23,39,39,39,39,66,85,62,97,66],47,163,[]⟩
]
noncomputable def out0 : List Frame := []
theorem check0 : run base page0 [initial] = some out0 := by decide +kernel

noncomputable def pages : List (List Op) := [page0]
theorem certified : Certified base pages :=
  ⟨by decide +kernel, .more check0 (.nil)⟩
end Heavy.AllLow.R_1023
namespace Heavy.AllLow.R_1024
set_option maxHeartbeats 6000000
set_option maxRecDepth 16384
noncomputable def base : List Nat := [17056,24896,34176,43520,52224,61440]

noncomputable def page0 : List Op := [
  .pay ⟨79,[0,0,0,0,0,16,15,16,15,16,17,17,14,29,31,31],17,62,[]⟩
]
noncomputable def out0 : List Frame := []
theorem check0 : run base page0 [initial] = some out0 := by decide +kernel

noncomputable def pages : List (List Op) := [page0]
theorem certified : Certified base pages :=
  ⟨by decide +kernel, .more check0 (.nil)⟩
end Heavy.AllLow.R_1024
namespace Heavy.AllLow.R_1025
set_option maxHeartbeats 6000000
set_option maxRecDepth 16384
noncomputable def base : List Nat := [17056,27648,35008,36352,53504,61440]

noncomputable def page0 : List Op := [
  .pay ⟨81,[0,0,0,0,0,7,7,14,0,30,23,30,23,23,30,30],21,60,[]⟩
]
noncomputable def out0 : List Frame := []
theorem check0 : run base page0 [initial] = some out0 := by decide +kernel

noncomputable def pages : List (List Op) := [page0]
theorem certified : Certified base pages :=
  ⟨by decide +kernel, .more check0 (.nil)⟩
end Heavy.AllLow.R_1025
namespace Heavy.AllLow.R_1026
set_option maxHeartbeats 6000000
set_option maxRecDepth 16384
noncomputable def base : List Nat := [17056,29696,33984,36352,51456,61440]

noncomputable def page0 : List Op := [
  .pay ⟨193,[0,0,0,0,0,16,24,40,3,55,63,42,63,63,82,66],48,145,[]⟩
]
noncomputable def out0 : List Frame := []
theorem check0 : run base page0 [initial] = some out0 := by decide +kernel

noncomputable def pages : List (List Op) := [page0]
theorem certified : Certified base pages :=
  ⟨by decide +kernel, .more check0 (.nil)⟩
end Heavy.AllLow.R_1026
namespace Heavy.AllLow.R_1027
set_option maxHeartbeats 6000000
set_option maxRecDepth 16384
noncomputable def base : List Nat := [17056,32824,33984,34560,59392,61440]

noncomputable def page0 : List Op := [
  .enter 32803,
  .pay ⟨46,[7,7,6,7,7,14,9,9,9,9,12,7,7,14,14,18],0,40,[]⟩,
  .image [0,2,1,3,4,5,6,7,8,9,10,11,12,13,14,15] [32803],
  .image [1,0,2,3,4,5,6,7,8,9,10,11,12,13,14,15] [32805],
  .enter 32901,
  .bundle [36898,33058] 36898 ⟨54,[7,7,7,9,9,16,7,14,13,13,13,7,11,11,18,20],0,47,[]⟩,
  .image [0,1,2,3,4,5,6,7,8,9,10,12,11,13,14,15] [36898],
  .enter 33346,
  .pay ⟨481,[51,72,51,79,79,151,93,144,72,144,93,51,51,102,174,172],12,418,[]⟩,
  .enter 33286,
  .pay ⟨108,[13,13,26,26,26,26,14,27,14,27,28,14,14,28,28,42],0,95,[]⟩,
  .image [2,1,0,3,4,5,6,7,8,9,10,11,12,13,14,15] [33286],
  .enter 37378,
  .pay ⟨191,[27,24,27,39,39,39,29,56,27,51,56,27,42,45,45,74],0,167,[32866]⟩,
  .image [0,1,2,3,4,5,6,7,8,9,10,12,11,13,14,15] [37378],
  .pay ⟨430,[54,0,54,81,81,94,54,121,81,94,135,54,54,108,121,189],39,364,[32866]⟩,
  .image [1,0,2,3,4,5,6,7,8,9,10,11,12,13,14,15] [32901],
  .image [0,1,2,3,4,5,8,9,6,7,10,11,12,13,14,15] [32901,32902],
  .image [0,2,1,3,4,5,6,7,8,9,10,11,12,13,14,15] [32901,33285],
  .enter 49155,
  .pay ⟨75,[11,11,10,12,12,22,14,14,14,14,18,12,12,24,25,29],0,65,[]⟩,
  .image [0,2,1,3,4,5,6,7,8,9,10,11,12,13,14,15] [49155],
  .image [1,0,2,3,4,5,6,7,8,9,10,11,12,13,14,15] [49157],
  .enter 7200,
  .pay ⟨62,[0,0,0,6,6,23,6,8,6,8,21,15,15,15,23,27],12,50,[]⟩,
  .enter 32913,
  .enter 9249,
  .pay ⟨827,[127,55,55,127,158,223,110,223,110,192,206,96,96,233,274,319],79,693,[]⟩,
  .enter 8584,
  .pay ⟨103,[17,0,0,20,20,20,17,34,20,20,20,6,6,29,29,46],17,86,[]⟩,
  .enter 16720,
  .pay ⟨43,[0,0,0,9,9,9,9,9,9,9,9,0,9,9,18,18],7,36,[]⟩,
  .enter 8784,
  .pay ⟨217,[22,11,11,33,50,45,39,56,45,62,67,22,22,50,56,89],22,184,[]⟩,
  .enter 17426,
  .pay ⟨107,[13,12,0,14,27,26,13,26,14,26,27,13,13,26,38,41],15,92,[]⟩,
  .image [0,2,1,3,4,5,6,7,8,9,10,11,12,13,14,15] [17426],
  .pay ⟨177,[10,0,0,29,39,42,19,42,29,42,48,19,19,38,51,86],39,147,[17417]⟩,
  .image [0,1,2,4,3,5,6,7,8,9,10,11,12,13,14,15] [32913],
  .image [1,0,2,3,4,5,6,7,8,9,10,11,12,13,14,15] [32913],
  .image [0,1,2,3,4,5,8,9,6,7,10,11,12,13,14,15] [32905,32913,32914],
  .image [0,2,1,3,4,5,6,7,8,9,10,11,12,13,14,15] [32914,33298],
  .enter 17425,
  .bundle [17418,17442,9250,9256,17441,17444,9249,9252,49162,49164,17417,17420] 17418 ⟨25,[3,3,3,4,4,7,6,6,6,6,9,3,3,6,6,10],0,22,[]⟩,
  .bundle [16712,16720] 16712 ⟨20,[1,0,0,4,5,4,4,4,4,4,5,1,3,4,8,8],3,17,[]⟩,
  .enter 16776,
  .pay ⟨74,[14,0,0,15,15,15,7,21,14,14,21,7,7,14,28,29],10,64,[]⟩,
  .image [0,1,2,3,4,5,8,9,6,7,10,11,12,13,14,15] [16776],
  .enter 8592,
  .pay ⟨907,[90,90,90,125,215,220,270,275,180,185,270,111,111,222,227,347],15,802,[]⟩,
  .image [0,1,2,3,4,5,8,9,6,7,10,11,12,13,14,15] [8592],
  .bundle [21512,17432,21520] 17432 ⟨1574,[33,0,0,282,315,386,198,302,198,302,429,99,348,447,584,645],312,1328,[]⟩,
  .image [0,1,2,3,4,5,6,7,8,9,10,12,11,13,14,15] [21512,21520],
  .enter 37377,
  .pay ⟨521,[66,0,0,62,95,128,87,120,54,120,141,54,99,120,153,236],99,443,[]⟩,
  .image [0,1,2,3,4,5,6,7,8,9,10,12,11,13,14,15] [37377],
  .image [0,1,2,3,4,5,8,9,6,7,10,11,12,13,14,15] [35329,37377],
  .enter 8848,
  .pay ⟨328,[39,27,27,43,82,82,54,93,54,93,93,39,39,78,90,121],21,292,[]⟩,
  .bundle [17426,17428] 17426 ⟨504,[60,60,60,65,125,120,105,115,105,115,165,72,72,84,154,194],15,429,[]⟩
]
noncomputable def out0 : List Frame := [⟨[17425],[],[8848,34945,36993,35329,37377,19464,19472,21512,17432,21520,8784,8592,16968,16776,16712,16720,17418,17442,9250,9256,17441,17444,9249,9252,49162,49164,17417,17420,32916,33300,33289,33297,33298,32914,32905,32913,7200,49158,49157,49155,32899,33283,33285,33286,32902,32901,32806,32805,32803],[17426,17428]⟩,⟨[],[],[32916,33300,33289,33297,33298,32914,32905,32913,7200,49158,49157,49155,32899,33283,33285,33286,32902,32901,32806,32805,32803],[17425]⟩]
theorem check0 : run base page0 [initial] = some out0 := by decide +kernel

noncomputable def page1 : List Op := [
  .enter 16784,
  .pay ⟨88,[6,0,0,12,21,16,21,25,15,16,27,6,6,12,31,39],18,76,[9504]⟩,
  .image [0,1,2,3,4,5,8,9,6,7,10,11,12,13,14,15] [16784],
  .enter 11296,
  .pay ⟨130,[12,0,0,28,40,40,13,25,13,25,38,20,8,28,40,54],24,114,[16736]⟩,
  .image [0,1,2,3,4,5,6,7,8,9,10,12,11,13,14,15] [11296],
  .enter 34849,
  .pay ⟨96,[13,0,0,7,19,27,12,19,12,19,24,13,12,24,31,43],21,86,[16736]⟩,
  .image [0,1,2,3,4,5,6,7,8,9,10,12,11,13,14,15] [34849],
  .enter 16736,
  .pay ⟨58,[6,0,0,8,14,16,9,11,9,11,18,6,6,12,20,24],12,50,[]⟩,
  .pay ⟨539,[0,0,0,81,81,128,81,128,81,128,162,54,54,108,155,270],141,479,[]⟩,
  .image [0,1,2,4,3,5,6,7,8,9,10,11,12,13,14,15] [17425],
  .image [1,0,2,3,4,5,6,7,8,9,10,11,12,13,14,15] [17417,17425],
  .image [0,2,1,3,4,5,6,7,8,9,10,11,12,13,14,15] [17418,17426],
  .bundle [9249,17441,17442,17444,9250,9252] 9249 ⟨781,[90,90,90,125,125,220,180,185,180,185,270,93,93,186,191,311],15,676,[]⟩,
  .enter 8592,
  .pay ⟨83,[0,0,0,10,18,18,22,30,15,15,29,6,6,20,20,37],16,67,[]⟩,
  .image [0,1,2,4,3,5,6,7,8,9,10,11,12,13,14,15] [8592],
  .image [0,1,2,3,4,5,8,9,6,7,10,11,12,13,14,15] [8584,8592],
  .bundle [16720,16712] 16720 ⟨43,[0,0,0,9,9,9,9,9,9,9,9,0,9,9,18,18],7,36,[]⟩,
  .enter 8544,
  .pay ⟨168,[0,0,0,35,35,70,35,35,35,35,35,19,19,38,38,73],25,143,[]⟩,
  .enter 16784,
  .pay ⟨198,[0,0,0,33,35,35,62,64,35,35,62,12,15,27,64,95],39,159,[]⟩,
  .image [0,1,2,4,3,5,6,7,8,9,10,11,12,13,14,15] [16784],
  .image [0,1,2,3,4,5,8,9,6,7,10,11,12,13,14,15] [16776,16784],
  .enter 8608,
  .pay ⟨10,[0,0,0,1,1,3,3,3,2,2,3,1,1,2,2,5],2,8,[]⟩,
  .image [0,1,2,3,4,5,8,9,6,7,10,11,12,13,14,15] [8608],
  .bundle [8840,8848] 8840 ⟨962,[0,0,0,137,137,212,177,255,177,255,354,81,81,165,240,476],231,812,[]⟩,
  .pay ⟨554,[0,0,0,74,74,125,69,120,69,120,138,69,69,138,189,281],153,470,[16736]⟩
]
noncomputable def out1 : List Frame := []
theorem check1 : run base page1 out0 = some out1 := by decide +kernel

noncomputable def pages : List (List Op) := [page0,page1]
theorem certified : Certified base pages :=
  ⟨by decide +kernel, .more check0 (.more check1 (.nil))⟩
end Heavy.AllLow.R_1027
namespace Heavy.AllLow.R_1028
set_option maxHeartbeats 6000000
set_option maxRecDepth 16384
noncomputable def base : List Nat := [17056,32824,35584,41152,52224,61440]

noncomputable def page0 : List Op := [
  .enter 33285,
  .enter 32806,
  .pay ⟨123,[14,13,27,20,20,34,28,29,15,30,15,29,15,42,30,49],3,106,[32899]⟩,
  .image [2,1,0,3,4,5,6,7,8,9,10,11,12,13,14,15] [32806],
  .enter 33826,
  .pay ⟨7,[1,1,1,1,1,2,1,1,1,2,1,1,2,2,2,3],0,6,[]⟩,
  .enter 32902,
  .pay ⟨108,[13,13,26,26,26,26,14,27,14,27,14,28,14,28,28,42],0,95,[]⟩,
  .image [2,1,0,3,4,5,6,7,8,9,10,11,12,13,14,15] [32902],
  .enter 33922,
  .pay ⟨498,[68,59,68,88,88,139,77,136,69,137,120,130,76,102,137,183],0,447,[]⟩,
  .pay ⟨488,[39,0,39,78,78,104,78,104,75,140,39,114,75,153,140,228],78,407,[]⟩,
  .image [1,0,2,3,4,5,6,7,8,9,10,11,12,13,14,15] [33285],
  .image [0,1,2,3,4,5,8,9,6,7,12,13,10,11,14,15] [33285,33286],
  .image [0,2,1,3,4,5,6,7,8,9,10,11,12,13,14,15] [32901,33285],
  .enter 32806,
  .pay ⟨373,[0,51,51,51,51,109,81,88,81,88,51,111,51,111,88,162],21,301,[]⟩,
  .image [1,0,2,3,4,5,6,7,8,9,10,11,12,13,14,15] [32806],
  .image [0,2,1,3,4,5,6,7,8,9,10,11,12,13,14,15] [32805],
  .enter 16712,
  .pay ⟨124,[0,0,0,31,7,31,24,24,24,24,24,24,24,24,48,55],21,103,[]⟩,
  .image [0,1,2,4,3,5,6,7,8,9,10,11,12,13,14,15] [16712],
  .enter 9736,
  .pay ⟨1015,[0,0,0,178,115,241,129,192,282,345,153,372,84,213,237,481],189,826,[]⟩,
  .image [0,1,2,4,3,5,6,7,8,9,10,11,12,13,14,15] [9736],
  .image [0,1,2,3,4,5,8,9,6,7,12,13,10,11,14,15] [9736,9744],
  .enter 32916,
  .pay ⟨509,[0,0,30,63,93,104,63,134,63,104,63,126,63,126,167,252],123,419,[10276]⟩,
  .image [0,2,1,3,4,5,6,7,8,9,10,11,12,13,14,15] [32916],
  .image [0,1,2,3,4,5,8,9,6,7,12,13,10,11,14,15] [32914,32916],
  .enter 9504,
  .pay ⟨56,[0,0,0,11,11,22,11,11,11,11,11,11,3,14,14,25],9,47,[]⟩,
  .image [0,1,2,3,4,5,8,9,6,7,12,13,10,11,14,15] [9504],
  .enter 36900,
  .bundle [10274,10273] 10274 ⟨460,[48,48,72,73,73,145,72,120,72,120,72,120,96,120,120,169],3,409,[49155]⟩,
  .pay ⟨49,[0,0,3,6,6,13,6,10,6,10,6,12,9,12,16,24],12,40,[]⟩,
  .image [0,2,1,3,4,5,6,7,8,9,10,11,12,13,14,15] [36900],
  .image [0,1,2,3,4,5,8,9,6,7,12,13,10,11,14,15] [36898],
  .image [1,0,2,3,4,5,6,7,8,9,10,11,12,13,14,15] [33826,36898],
  .enter 32809,
  .pay ⟨68,[6,0,0,12,6,17,9,14,9,14,9,18,9,18,23,33],15,56,[10274,10276]⟩,
  .image [0,1,2,4,3,5,6,7,8,9,10,11,12,13,14,15] [32809],
  .image [1,0,2,3,4,5,6,7,8,9,10,11,12,13,14,15] [32809,32817],
  .enter 10276,
  .enter 16736,
  .pay ⟨84,[0,0,11,11,11,27,12,15,12,15,12,23,12,23,27,35],11,73,[]⟩,
  .bundle [18512,18504] 18512 ⟨52,[0,0,3,9,9,13,9,10,3,10,12,18,6,12,19,21],9,43,[]⟩,
  .image [0,1,2,3,4,5,8,9,6,7,12,13,10,11,14,15] [18504,18512],
  .enter 49157,
  .pay ⟨89,[11,0,11,14,14,25,11,22,11,22,11,22,11,22,33,36],9,72,[]⟩,
  .image [1,0,2,3,4,5,6,7,8,9,10,11,12,13,14,15] [49157],
  .bundle [10274,10273] 10274 ⟨767,[102,102,102,125,125,239,111,165,111,165,144,213,144,213,198,278],18,701,[]⟩,
  .bundle [32866,33058] 32866 ⟨22,[0,3,3,3,3,7,3,4,3,4,3,6,3,6,7,9],3,19,[]⟩,
  .image [1,0,2,3,4,5,6,7,8,9,10,11,12,13,14,15] [32866,33058],
  .pay ⟨209,[0,0,27,32,32,59,27,54,27,54,27,54,27,54,54,86],42,194,[]⟩,
  .image [0,2,1,3,4,5,6,7,8,9,10,11,12,13,14,15] [10276],
  .image [1,0,2,3,4,5,6,7,8,9,10,11,12,13,14,15] [10274],
  .enter 6304,
  .pay ⟨165,[0,0,0,17,17,54,31,54,14,37,23,37,23,40,46,77],34,131,[]⟩,
  .image [0,1,2,3,4,5,8,9,6,7,12,13,10,11,14,15] [6304],
  .enter 16736,
  .pay ⟨16,[0,0,0,1,1,7,3,3,3,3,3,3,3,3,6,7],3,13,[]⟩,
  .enter 16968,
  .pay ⟨198,[0,0,0,35,33,35,35,35,27,64,6,33,56,56,64,95],39,159,[]⟩
]
noncomputable def out0 : List Frame := [⟨[],[],[16736,9760,6304,10273,10274,10276,32810,32818,32817,32809,33825,36897,33826,36898,36900,6240,9504,33298,33300,32914,32916,6280,6288,9744,9736,16720,16712,32803,32805,32806,32899,33283,32901,32902,33286,33285],[16968]⟩]
theorem check0 : run base page0 [initial] = some out0 := by decide +kernel

noncomputable def page1 : List Op := [
  .image [0,1,2,4,3,5,6,7,8,9,10,11,12,13,14,15] [16968],
  .image [0,1,2,3,4,5,8,9,6,7,12,13,10,11,14,15] [16968,16976],
  .pay ⟨97,[0,0,0,13,13,22,12,21,12,21,12,24,12,24,33,49],27,82,[]⟩
]
noncomputable def out1 : List Frame := []
theorem check1 : run base page1 out0 = some out1 := by decide +kernel

noncomputable def pages : List (List Op) := [page0,page1]
theorem certified : Certified base pages :=
  ⟨by decide +kernel, .more check0 (.more check1 (.nil))⟩
end Heavy.AllLow.R_1028
namespace Heavy.AllLow.R_1029
set_option maxHeartbeats 6000000
set_option maxRecDepth 16384
noncomputable def base : List Nat := [17056,33984,34560,36912,59392,61440]

noncomputable def page0 : List Op := [
  .enter 32899,
  .enter 32908,
  .pay ⟨148,[21,21,21,21,24,31,21,49,21,28,42,21,36,33,40,57],0,127,[]⟩,
  .enter 32812,
  .pay ⟨102,[13,13,13,13,14,27,13,26,26,26,26,13,24,23,36,37],0,89,[]⟩,
  .pay ⟨41,[3,3,0,0,6,9,3,9,6,9,9,3,14,11,14,20],9,32,[33292]⟩,
  .image [0,2,1,3,4,5,6,7,8,9,10,11,12,13,14,15] [32899],
  .image [0,1,2,3,4,5,8,9,6,7,10,11,12,13,14,15] [32899,32901],
  .image [1,0,2,3,4,5,6,7,8,9,10,11,12,13,14,15] [32901,33285],
  .image [0,1,3,2,4,5,6,7,8,9,10,11,12,13,14,15] [32901,32902,33285,33286],
  .image [0,2,1,3,4,5,6,7,8,9,10,11,12,13,14,15] [32906,33290],
  .enter 6528,
  .pay ⟨364,[0,0,0,0,32,69,81,118,59,59,81,59,91,81,118,172],74,290,[]⟩,
  .image [0,1,2,3,4,5,8,9,6,7,10,11,12,13,14,15] [6528],
  .enter 32812,
  .pay ⟨27,[0,0,3,3,3,8,3,5,3,5,6,3,7,7,9,13],6,21,[]⟩,
  .image [0,2,1,3,4,5,6,7,8,9,10,11,12,13,14,15] [32812],
  .image [1,0,2,3,4,5,6,7,8,9,10,11,12,13,14,15] [32810],
  .image [0,1,3,2,4,5,6,7,8,9,10,11,12,13,14,15] [32809,32810],
  .image [0,2,1,3,4,5,6,7,8,9,10,11,12,13,14,15] [32805],
  .enter 9256,
  .pay ⟨137,[0,0,0,18,33,44,15,26,15,26,33,0,48,33,41,63],30,107,[]⟩,
  .image [0,1,3,2,4,5,6,7,8,9,10,11,12,13,14,15] [9256],
  .image [0,2,1,3,4,5,6,7,8,9,10,11,12,13,14,15] [9252],
  .image [1,0,2,3,4,5,6,7,8,9,10,11,12,13,14,15] [9250],
  .enter 8784,
  .pay ⟨118,[0,0,0,0,21,22,21,22,21,43,42,6,24,30,31,51],24,94,[]⟩,
  .image [0,1,2,3,4,5,8,9,6,7,10,11,12,13,14,15] [8784],
  .enter 8544,
  .pay ⟨21,[0,0,0,0,4,8,4,4,4,4,4,2,7,5,5,9],4,17,[]⟩,
  .enter 17432,
  .pay ⟨24,[0,0,0,4,4,5,3,5,3,5,7,0,7,7,9,10],5,19,[]⟩,
  .image [0,1,3,2,4,5,6,7,8,9,10,11,12,13,14,15] [17432],
  .image [0,2,1,3,4,5,6,7,8,9,10,11,12,13,14,15] [17428],
  .image [1,0,2,3,4,5,6,7,8,9,10,11,12,13,14,15] [17426],
  .pay ⟨10,[0,0,0,0,1,2,1,2,1,2,2,1,3,3,4,5],3,8,[16720]⟩
]
noncomputable def out0 : List Frame := []
theorem check0 : run base page0 [initial] = some out0 := by decide +kernel

noncomputable def pages : List (List Op) := [page0]
theorem certified : Certified base pages :=
  ⟨by decide +kernel, .more check0 (.nil)⟩
end Heavy.AllLow.R_1029
namespace Heavy.AllLow.R_1030
set_option maxHeartbeats 6000000
set_option maxRecDepth 16384
noncomputable def base : List Nat := [17056,34560,35968,37440,59392,61440]

noncomputable def page0 : List Op := [
  .pay ⟨4,[0,0,0,0,0,1,1,1,0,1,1,1,1,1,1,2],1,3,[]⟩
]
noncomputable def out0 : List Frame := []
theorem check0 : run base page0 [initial] = some out0 := by decide +kernel

noncomputable def pages : List (List Op) := [page0]
theorem certified : Certified base pages :=
  ⟨by decide +kernel, .more check0 (.nil)⟩
end Heavy.AllLow.R_1030
namespace Heavy.AllLow.R_1031
set_option maxHeartbeats 6000000
set_option maxRecDepth 16384
noncomputable def base : List Nat := [17056,35584,36912,41152,52224,61440]

noncomputable def page0 : List Op := [
  .enter 32905,
  .bundle [32902,32806] 32902 ⟨91,[12,12,12,12,12,24,12,24,18,18,12,18,25,25,25,37],0,79,[]⟩,
  .pay ⟨99,[6,0,0,6,12,20,6,20,12,20,6,18,37,31,39,49],24,75,[33286]⟩,
  .image [1,0,2,3,4,5,6,7,8,9,10,11,12,13,14,15] [32905],
  .image [0,1,3,2,4,5,6,7,8,9,10,11,12,13,14,15] [32905,32906],
  .image [0,1,2,3,6,7,4,5,8,9,10,11,13,12,14,15] [32901,32902,32905,32906],
  .image [0,2,1,3,4,5,6,7,8,9,10,11,12,13,14,15] [32805,32810,32901,32906],
  .enter 6273,
  .pay ⟨151,[12,0,0,0,6,30,30,42,18,30,12,30,43,55,49,73],36,115,[]⟩,
  .image [1,0,2,3,4,5,6,7,8,9,10,11,12,13,14,15] [6273],
  .image [0,1,2,3,6,7,4,5,8,9,10,11,13,12,14,15] [6273,6274],
  .image [0,2,1,3,4,5,6,7,8,9,10,11,12,13,14,15] [6274,10274],
  .image [0,1,3,2,4,5,6,7,8,9,10,11,12,13,14,15] [6276,10276],
  .enter 33283,
  .pay ⟨27,[3,3,0,0,3,5,3,5,3,8,3,6,7,7,9,13],6,21,[]⟩,
  .image [0,2,1,3,4,5,6,7,8,9,10,11,12,13,14,15] [33283],
  .image [1,0,2,3,4,5,6,7,8,9,10,11,12,13,14,15] [33285],
  .image [0,1,3,2,4,5,6,7,8,9,10,11,12,13,14,15] [33285,33286],
  .image [0,2,1,3,4,5,6,7,8,9,10,11,12,13,14,15] [33290],
  .enter 9744,
  .pay ⟨115,[0,0,0,0,18,37,19,20,37,38,18,37,19,20,20,56],21,94,[]⟩,
  .image [0,1,2,3,6,7,4,5,8,9,10,11,13,12,14,15] [9744],
  .enter 16720,
  .pay ⟨33,[0,0,0,0,5,7,5,7,5,7,6,6,9,9,12,15],6,27,[]⟩,
  .pay ⟨61,[0,0,0,0,6,12,6,12,6,12,6,12,19,19,25,31],18,49,[5504,9504]⟩
]
noncomputable def out0 : List Frame := []
theorem check0 : run base page0 [initial] = some out0 := by decide +kernel

noncomputable def pages : List (List Op) := [page0]
theorem certified : Certified base pages :=
  ⟨by decide +kernel, .more check0 (.nil)⟩
end Heavy.AllLow.R_1031
namespace Heavy.AllLow.R_1032
set_option maxHeartbeats 6000000
set_option maxRecDepth 16384
noncomputable def base : List Nat := [17088,21760,33184,36352,59392,61440]

noncomputable def page0 : List Op := [
  .pay ⟨78,[0,0,0,0,0,9,11,20,20,20,20,20,20,20,31,29],18,60,[]⟩
]
noncomputable def out0 : List Frame := []
theorem check0 : run base page0 [initial] = some out0 := by decide +kernel

noncomputable def pages : List (List Op) := [page0]
theorem certified : Certified base pages :=
  ⟨by decide +kernel, .more check0 (.nil)⟩
end Heavy.AllLow.R_1032
namespace Heavy.AllLow.R_1033
set_option maxHeartbeats 6000000
set_option maxRecDepth 16384
noncomputable def base : List Nat := [17088,22784,33184,43520,52224,61440]

noncomputable def page0 : List Op := [
  .pay ⟨62,[0,0,0,0,0,7,7,14,17,17,7,17,17,17,24,24],14,48,[]⟩
]
noncomputable def out0 : List Frame := []
theorem check0 : run base page0 [initial] = some out0 := by decide +kernel

noncomputable def pages : List (List Op) := [page0]
theorem certified : Certified base pages :=
  ⟨by decide +kernel, .more check0 (.nil)⟩
end Heavy.AllLow.R_1033
namespace Heavy.AllLow.R_1034
set_option maxHeartbeats 6000000
set_option maxRecDepth 16384
noncomputable def base : List Nat := [17088,33888,36352,45184,51456,61440]

noncomputable def page0 : List Op := [
  .pay ⟨109,[0,0,0,0,0,12,35,32,6,32,12,15,32,32,38,50],27,82,[]⟩
]
noncomputable def out0 : List Frame := []
theorem check0 : run base page0 [initial] = some out0 := by decide +kernel

noncomputable def pages : List (List Op) := [page0]
theorem certified : Certified base pages :=
  ⟨by decide +kernel, .more check0 (.nil)⟩
end Heavy.AllLow.R_1034
namespace Heavy.AllLow.R_1035
set_option maxHeartbeats 6000000
set_option maxRecDepth 16384
noncomputable def base : List Nat := [17168,26752,36096,36352,49248,61440]

noncomputable def page0 : List Op := [
  .pay ⟨170,[0,0,0,0,49,12,12,12,49,49,49,61,6,18,79,67],42,128,[]⟩
]
noncomputable def out0 : List Frame := []
theorem check0 : run base page0 [initial] = some out0 := by decide +kernel

noncomputable def pages : List (List Op) := [page0]
theorem certified : Certified base pages :=
  ⟨by decide +kernel, .more check0 (.nil)⟩
end Heavy.AllLow.R_1035
namespace Heavy.AllLow.R_1036
set_option maxHeartbeats 6000000
set_option maxRecDepth 16384
noncomputable def base : List Nat := [17168,27648,35200,36352,49248,61440]

noncomputable def page0 : List Op := [
  .pay ⟨79,[0,0,0,0,9,9,9,6,15,23,23,29,14,23,32,29],18,61,[]⟩
]
noncomputable def out0 : List Frame := []
theorem check0 : run base page0 [initial] = some out0 := by decide +kernel

noncomputable def pages : List (List Op) := [page0]
theorem certified : Certified base pages :=
  ⟨by decide +kernel, .more check0 (.nil)⟩
end Heavy.AllLow.R_1036
namespace Heavy.AllLow.R_1037
set_option maxHeartbeats 6000000
set_option maxRecDepth 16384
noncomputable def base : List Nat := [17184,21568,26752,36096,36352,61440]

noncomputable def page0 : List Op := [
  .pay ⟨26,[0,0,0,0,0,7,2,2,7,7,9,9,4,4,11,9],6,20,[]⟩
]
noncomputable def out0 : List Frame := []
theorem check0 : run base page0 [initial] = some out0 := by decide +kernel

noncomputable def pages : List (List Op) := [page0]
theorem certified : Certified base pages :=
  ⟨by decide +kernel, .more check0 (.nil)⟩
end Heavy.AllLow.R_1037
namespace Heavy.AllLow.R_1038
set_option maxHeartbeats 6000000
set_option maxRecDepth 16384
noncomputable def base : List Nat := [17184,22592,36096,36352,57472,61440]

noncomputable def page0 : List Op := [
  .pay ⟨68,[0,0,0,0,0,19,3,0,19,19,19,22,12,9,31,28],18,50,[]⟩
]
noncomputable def out0 : List Frame := []
theorem check0 : run base page0 [initial] = some out0 := by decide +kernel

noncomputable def pages : List (List Op) := [page0]
theorem certified : Certified base pages :=
  ⟨by decide +kernel, .more check0 (.nil)⟩
end Heavy.AllLow.R_1038
namespace Heavy.AllLow.R_1039
set_option maxHeartbeats 6000000
set_option maxRecDepth 16384
noncomputable def base : List Nat := [17184,27648,36352,39168,49344,61440]

noncomputable def page0 : List Op := [
  .pay ⟨33,[0,0,0,0,0,7,3,3,7,7,9,9,7,9,17,10],7,26,[]⟩
]
noncomputable def out0 : List Frame := []
theorem check0 : run base page0 [initial] = some out0 := by decide +kernel

noncomputable def pages : List (List Op) := [page0]
theorem certified : Certified base pages :=
  ⟨by decide +kernel, .more check0 (.nil)⟩
end Heavy.AllLow.R_1039
namespace Heavy.AllLow.R_1040
set_option maxHeartbeats 6000000
set_option maxRecDepth 16384
noncomputable def base : List Nat := [17184,30720,36096,36352,49344,61440]

noncomputable def page0 : List Op := [
  .pay ⟨55,[0,0,0,0,0,13,4,4,13,13,13,13,13,13,30,17],12,43,[]⟩
]
noncomputable def out0 : List Frame := []
theorem check0 : run base page0 [initial] = some out0 := by decide +kernel

noncomputable def pages : List (List Op) := [page0]
theorem certified : Certified base pages :=
  ⟨by decide +kernel, .more check0 (.nil)⟩
end Heavy.AllLow.R_1040
namespace Heavy.AllLow.R_1041
set_option maxHeartbeats 6000000
set_option maxRecDepth 16384
noncomputable def base : List Nat := [17216,18592,33664,41056,52224,61440]

noncomputable def page0 : List Op := [
  .pay ⟨5,[0,0,0,0,0,1,1,1,1,1,0,1,2,2,2,2],1,4,[]⟩
]
noncomputable def out0 : List Frame := []
theorem check0 : run base page0 [initial] = some out0 := by decide +kernel

noncomputable def pages : List (List Op) := [page0]
theorem certified : Certified base pages :=
  ⟨by decide +kernel, .more check0 (.nil)⟩
end Heavy.AllLow.R_1041
namespace Heavy.AllLow.R_1042
set_option maxHeartbeats 6000000
set_option maxRecDepth 16384
noncomputable def base : List Nat := [17216,26752,36096,36352,37056,61440]

noncomputable def page0 : List Op := [
  .pay ⟨9,[0,0,0,0,0,0,2,1,2,2,3,3,2,2,3,4],2,7,[]⟩
]
noncomputable def out0 : List Frame := []
theorem check0 : run base page0 [initial] = some out0 := by decide +kernel

noncomputable def pages : List (List Op) := [page0]
theorem certified : Certified base pages :=
  ⟨by decide +kernel, .more check0 (.nil)⟩
end Heavy.AllLow.R_1042
namespace Heavy.AllLow.R_1043
set_option maxHeartbeats 6000000
set_option maxRecDepth 16384
noncomputable def base : List Nat := [17216,32880,35200,45568,52224,61440]

noncomputable def page0 : List Op := [
  .pay ⟨98,[0,0,0,0,8,8,35,6,33,27,6,12,27,27,33,47],24,74,[]⟩
]
noncomputable def out0 : List Frame := []
theorem check0 : run base page0 [initial] = some out0 := by decide +kernel

noncomputable def pages : List (List Op) := [page0]
theorem certified : Certified base pages :=
  ⟨by decide +kernel, .more check0 (.nil)⟩
end Heavy.AllLow.R_1043
namespace Heavy.AllLow.R_1044
set_option maxHeartbeats 6000000
set_option maxRecDepth 16384
noncomputable def base : List Nat := [17216,33888,36352,37248,59392,61440]

noncomputable def page0 : List Op := [
  .pay ⟨4,[0,0,0,0,0,0,1,1,1,1,1,1,1,1,1,2],1,3,[]⟩
]
noncomputable def out0 : List Frame := []
theorem check0 : run base page0 [initial] = some out0 := by decide +kernel

noncomputable def pages : List (List Op) := [page0]
theorem certified : Certified base pages :=
  ⟨by decide +kernel, .more check0 (.nil)⟩
end Heavy.AllLow.R_1044
namespace Heavy.AllLow.R_1045
set_option maxHeartbeats 6000000
set_option maxRecDepth 16384
noncomputable def base : List Nat := [17216,34176,36960,43520,52224,61440]

noncomputable def page0 : List Op := [
  .pay ⟨29,[0,0,0,0,0,1,7,1,7,7,7,7,7,7,12,14],8,21,[]⟩
]
noncomputable def out0 : List Frame := []
theorem check0 : run base page0 [initial] = some out0 := by decide +kernel

noncomputable def pages : List (List Op) := [page0]
theorem certified : Certified base pages :=
  ⟨by decide +kernel, .more check0 (.nil)⟩
end Heavy.AllLow.R_1045
namespace Heavy.AllLow.R_1046
set_option maxHeartbeats 6000000
set_option maxRecDepth 16384
noncomputable def base : List Nat := [17216,36096,36352,36960,57472,61440]

noncomputable def page0 : List Op := [
  .pay ⟨68,[0,0,0,0,0,3,22,0,19,19,19,19,12,9,28,31],18,50,[]⟩
]
noncomputable def out0 : List Frame := []
theorem check0 : run base page0 [initial] = some out0 := by decide +kernel

noncomputable def pages : List (List Op) := [page0]
theorem certified : Certified base pages :=
  ⟨by decide +kernel, .more check0 (.nil)⟩
end Heavy.AllLow.R_1046
namespace Heavy.AllLow.R_1047
set_option maxHeartbeats 6000000
set_option maxRecDepth 16384
noncomputable def base : List Nat := [17280,17504,36352,38144,59392,61440]

noncomputable def page0 : List Op := [
  .pay ⟨139,[0,0,0,0,0,27,27,28,28,28,54,27,27,27,55,54],30,109,[]⟩
]
noncomputable def out0 : List Frame := []
theorem check0 : run base page0 [initial] = some out0 := by decide +kernel

noncomputable def pages : List (List Op) := [page0]
theorem certified : Certified base pages :=
  ⟨by decide +kernel, .more check0 (.nil)⟩
end Heavy.AllLow.R_1047
namespace Heavy.AllLow.R_1048
set_option maxHeartbeats 6000000
set_option maxRecDepth 16384
noncomputable def base : List Nat := [17280,17600,36352,38144,59392,61440]

noncomputable def page0 : List Op := [
  .pay ⟨53,[0,0,0,0,0,0,10,20,10,10,20,10,10,10,20,20],13,40,[]⟩
]
noncomputable def out0 : List Frame := []
theorem check0 : run base page0 [initial] = some out0 := by decide +kernel

noncomputable def pages : List (List Op) := [page0]
theorem certified : Certified base pages :=
  ⟨by decide +kernel, .more check0 (.nil)⟩
end Heavy.AllLow.R_1048
namespace Heavy.AllLow.R_1049
set_option maxHeartbeats 6000000
set_option maxRecDepth 16384
noncomputable def base : List Nat := [17280,21760,33984,36352,59392,61440]

noncomputable def page0 : List Op := [
  .pay ⟨94,[0,0,0,0,0,0,3,22,22,22,25,22,22,19,41,44],28,66,[]⟩
]
noncomputable def out0 : List Frame := []
theorem check0 : run base page0 [initial] = some out0 := by decide +kernel

noncomputable def pages : List (List Op) := [page0]
theorem certified : Certified base pages :=
  ⟨by decide +kernel, .more check0 (.nil)⟩
end Heavy.AllLow.R_1049
namespace Heavy.AllLow.R_1050
set_option maxHeartbeats 6000000
set_option maxRecDepth 16384
noncomputable def base : List Nat := [17280,24672,35008,41728,52224,61440]

noncomputable def page0 : List Op := [
  .pay ⟨28,[0,0,0,0,0,4,4,7,7,7,6,6,5,9,11,11],6,22,[]⟩
]
noncomputable def out0 : List Frame := []
theorem check0 : run base page0 [initial] = some out0 := by decide +kernel

noncomputable def pages : List (List Op) := [page0]
theorem certified : Certified base pages :=
  ⟨by decide +kernel, .more check0 (.nil)⟩
end Heavy.AllLow.R_1050
namespace Heavy.AllLow.R_1051
set_option maxHeartbeats 6000000
set_option maxRecDepth 16384
noncomputable def base : List Nat := [17280,32992,36352,38144,59392,61440]

noncomputable def page0 : List Op := [
  .pay ⟨43,[0,0,0,0,0,4,4,13,9,9,9,9,9,9,18,22],12,31,[]⟩
]
noncomputable def out0 : List Frame := []
theorem check0 : run base page0 [initial] = some out0 := by decide +kernel

noncomputable def pages : List (List Op) := [page0]
theorem certified : Certified base pages :=
  ⟨by decide +kernel, .more check0 (.nil)⟩
end Heavy.AllLow.R_1051
namespace Heavy.AllLow.R_1052
set_option maxHeartbeats 6000000
set_option maxRecDepth 16384
noncomputable def base : List Nat := [17280,32992,36352,45312,52224,61440]

noncomputable def page0 : List Op := [
  .pay ⟨13,[0,0,0,0,0,1,1,4,3,3,3,3,3,3,3,7],3,10,[]⟩
]
noncomputable def out0 : List Frame := []
theorem check0 : run base page0 [initial] = some out0 := by decide +kernel

noncomputable def pages : List (List Op) := [page0]
theorem certified : Certified base pages :=
  ⟨by decide +kernel, .more check0 (.nil)⟩
end Heavy.AllLow.R_1052
namespace Heavy.AllLow.R_1053
set_option maxHeartbeats 6000000
set_option maxRecDepth 16384
noncomputable def base : List Nat := [17280,32992,38144,43520,52224,61440]

noncomputable def page0 : List Op := [
  .pay ⟨13,[0,0,0,0,0,1,1,4,3,3,3,3,3,3,3,7],3,10,[]⟩
]
noncomputable def out0 : List Frame := []
theorem check0 : run base page0 [initial] = some out0 := by decide +kernel

noncomputable def pages : List (List Op) := [page0]
theorem certified : Certified base pages :=
  ⟨by decide +kernel, .more check0 (.nil)⟩
end Heavy.AllLow.R_1053
namespace Heavy.AllLow.R_1054
set_option maxHeartbeats 6000000
set_option maxRecDepth 16384
noncomputable def base : List Nat := [17420,17456,33984,34560,59392,61440]

noncomputable def page0 : List Op := [
  .pay ⟨32,[5,5,5,5,5,5,5,5,5,5,10,5,7,12,12,12],0,27,[]⟩
]
noncomputable def out0 : List Frame := []
theorem check0 : run base page0 [initial] = some out0 := by decide +kernel

noncomputable def pages : List (List Op) := [page0]
theorem certified : Certified base pages :=
  ⟨by decide +kernel, .more check0 (.nil)⟩
end Heavy.AllLow.R_1054
namespace Heavy.AllLow.R_1055
set_option maxHeartbeats 6000000
set_option maxRecDepth 16384
noncomputable def base : List Nat := [17432,17504,34432,34560,59392,61440]

noncomputable def page0 : List Op := [
  .enter 16772,
  .pay ⟨76,[0,0,21,5,5,5,5,21,21,21,31,4,4,8,35,29],16,60,[16899]⟩,
  .image [0,2,1,3,4,5,6,7,8,9,10,11,12,13,14,15] [16772],
  .image [0,1,2,3,4,5,6,11,12,13,14,7,8,9,10,15] [16770,16772],
  .image [1,0,2,3,4,5,6,7,8,9,10,11,12,13,14,15] [7170,16770],
  .enter 32844,
  .enter 32850,
  .pay ⟨456,[0,62,62,67,67,62,124,47,47,94,161,47,47,94,161,203],77,332,[]⟩,
  .image [1,0,2,3,4,5,6,7,8,9,10,11,12,13,14,15] [32850],
  .image [0,1,2,6,5,4,3,7,8,9,10,11,12,13,14,15] [32849,32850],
  .enter 32818,
  .pay ⟨210,[0,40,40,43,43,43,43,28,28,56,62,28,28,56,62,84],12,170,[]⟩,
  .image [1,0,2,3,4,5,6,7,8,9,10,11,12,13,14,15] [32818],
  .enter 7176,
  .pay ⟨60,[0,0,0,17,0,5,5,3,3,6,28,17,17,17,22,23],15,45,[]⟩,
  .image [0,1,2,3,4,5,6,11,12,13,14,7,8,9,10,15] [7176],
  .image [0,1,2,6,5,4,3,7,8,9,10,11,12,13,14,15] [7176,16776],
  .bundle [32842,32856] 32842 ⟨9,[0,1,1,2,1,1,2,1,1,2,3,1,1,2,3,4],2,7,[]⟩,
  .image [1,0,2,3,4,5,6,7,8,9,10,11,12,13,14,15] [32842],
  .enter 32852,
  .pay ⟨67,[0,0,20,20,20,0,20,3,3,6,26,3,3,6,26,32],15,52,[]⟩,
  .image [0,1,2,6,5,4,3,7,8,9,10,11,12,13,14,15] [32852],
  .bundle [9222,9221,9348,33795,34050,33921,49155,49282,49410] 9222 ⟨31,[5,5,5,5,5,5,5,5,5,5,10,5,6,11,11,11],0,26,[]⟩,
  .image [0,1,2,3,4,5,6,11,12,13,14,7,8,9,10,15] [9221,9222,34050],
  .bundle [8784,41008] 8784 ⟨177,[21,21,22,42,42,43,43,22,22,44,65,22,22,44,65,46],4,153,[]⟩,
  .image [0,1,2,6,5,4,3,7,8,9,10,11,12,13,14,15] [8784],
  .enter 8776,
  .pay ⟨179,[24,24,25,49,26,26,49,26,26,52,54,26,26,52,54,56],0,157,[]⟩,
  .enter 9282,
  .enter 34888,
  .pay ⟨1964,[45,45,45,415,325,325,415,137,137,229,879,415,75,445,725,719],505,1414,[]⟩,
  .image [0,1,2,3,4,5,6,7,8,9,10,12,11,13,14,15] [34888],
  .enter 9225,
  .pay ⟨281,[30,30,30,60,30,30,60,30,30,60,120,23,23,76,76,106],55,226,[]⟩,
  .enter 34896,
  .pay ⟨2044,[181,192,274,329,329,340,614,181,181,362,768,329,223,470,618,733],269,1775,[]⟩,
  .image [0,1,2,3,4,5,6,7,8,9,10,12,11,13,14,15] [34896],
  .enter 16906,
  .pay ⟨86,[0,15,5,20,15,15,20,9,9,18,33,9,9,18,33,26],15,71,[]⟩,
  .enter 9226,
  .pay ⟨444,[0,55,55,80,25,60,115,27,27,54,194,15,45,115,145,169],135,369,[]⟩,
  .enter 9480,
  .pay ⟨238,[25,25,50,55,30,30,55,25,50,50,85,29,29,58,68,83],20,218,[]⟩,
  .image [0,1,2,3,4,5,6,8,7,9,10,11,12,13,14,15] [9480],
  .bundle [32968,32976] 32968 ⟨129,[0,0,0,25,25,25,25,30,0,30,55,7,7,14,64,44],35,94,[]⟩,
  .image [0,1,2,3,4,5,6,8,7,9,10,11,12,13,14,15] [32968,32976],
  .pay ⟨178,[0,13,18,18,18,49,49,13,18,31,80,18,18,36,72,54],44,152,[]⟩,
  .image [1,0,2,3,4,5,6,7,8,9,10,11,12,13,14,15] [9282],
  .image [0,1,2,3,4,5,6,11,12,13,14,7,8,9,10,15] [9281,9282],
  .image [0,1,2,6,5,4,3,7,8,9,10,11,12,13,14,15] [9281,9282,16961,16962],
  .pay ⟨168,[0,0,23,23,23,23,23,19,19,38,61,19,19,38,61,76],46,141,[]⟩,
  .image [0,1,2,4,3,5,6,7,8,9,10,11,12,13,14,15] [32844],
  .image [0,1,2,3,4,6,5,7,8,9,10,11,12,13,14,15] [32844,32852],
  .image [0,2,1,3,4,5,6,7,8,9,10,11,12,13,14,15] [32812,32820,32844,32852],
  .image [1,0,2,3,4,5,6,7,8,9,10,11,12,13,14,15] [32810,32818,32842,32850],
  .enter 7200,
  .pay ⟨60,[0,0,0,5,5,17,0,3,3,6,28,17,17,17,22,23],15,45,[]⟩,
  .image [0,1,2,3,4,6,5,7,8,9,10,11,12,13,14,15] [7200],
  .image [0,1,2,3,4,5,6,11,12,13,14,7,8,9,10,15] [7200,7232],
  .image [0,1,2,5,6,3,4,7,8,9,10,11,12,13,14,15] [7200,7232,16800,16832],
  .bundle [9222,9219,9221] 9222 ⟨141,[23,23,23,23,23,23,23,24,24,26,49,23,23,47,47,49],0,119,[]⟩,
  .image [0,1,2,3,4,5,6,11,12,13,14,7,8,9,10,15] [9219,9221,9222],
  .bundle [34864,34856,34888,41000,41032] 34864 ⟨129,[0,0,0,25,25,25,25,7,7,14,64,30,0,30,55,44],35,94,[]⟩,
  .image [0,1,2,3,4,5,6,11,12,13,14,7,8,9,10,15] [34856,41000,41032],
  .image [0,1,2,3,4,5,6,8,7,9,10,12,11,13,14,15] [34856,34888]
]
noncomputable def out0 : List Frame := [⟨[],[],[16899,16901,16902,9222,9219,9221,7176,7184,16776,16784,16800,16832,7232,7200,32809,32817,32841,32849,32810,32818,32842,32850,32812,32820,32852,32844,7169,16769,7170,7172,16770,16772],[36904,36936,32936,33320,33352,34864,34856,34888,41000,41032]⟩]
theorem check0 : run base page0 [initial] = some out0 := by decide +kernel

noncomputable def page1 : List Op := [
  .bundle [8752,8744,8784,8776,32824,32880,32856,32872] 8752 ⟨225,[27,27,27,54,54,54,54,28,28,56,83,28,28,56,83,58],5,194,[]⟩,
  .enter 9226,
  .enter 16930,
  .pay ⟨50,[0,8,0,9,4,11,8,1,8,12,21,3,4,12,19,16],14,40,[]⟩,
  .image [0,1,2,3,4,6,5,7,8,9,10,11,12,13,14,15] [16930],
  .enter 9252,
  .pay ⟨194,[0,15,15,30,15,30,15,20,30,50,95,12,12,54,54,74],60,149,[7296]⟩,
  .image [0,1,2,3,4,6,5,7,8,9,10,11,12,13,14,15] [9252],
  .image [2,1,0,3,4,5,6,7,8,9,10,11,12,13,14,15] [9252,9284],
  .enter 7296,
  .pay ⟨637,[0,57,0,114,57,63,63,123,82,82,268,123,123,180,243,205],132,505,[33797]⟩,
  .image [0,1,2,3,4,5,6,8,7,9,10,11,12,13,14,15] [7296],
  .enter 20994,
  .pay ⟨214,[27,45,27,45,45,30,30,27,27,54,75,28,48,49,79,58],9,196,[24960]⟩,
  .image [0,1,2,3,4,5,6,7,8,9,10,12,11,13,14,15] [20994],
  .pay ⟨194,[0,4,0,27,23,15,15,23,23,46,88,19,19,42,76,84],68,149,[]⟩,
  .image [0,1,2,4,3,5,6,7,8,9,10,11,12,13,14,15] [9226],
  .image [1,0,2,3,4,5,6,7,8,9,10,11,12,13,14,15] [9226,9234],
  .image [0,1,2,3,4,5,6,11,12,13,14,7,8,9,10,15] [9225,9226,9233,9234],
  .image [0,1,2,5,6,3,4,7,8,9,10,11,12,13,14,15] [9225,9226,9233,9234,16905,16906,16913,16914],
  .image [0,2,1,3,4,5,6,7,8,9,10,11,12,13,14,15] [9226,9234,9250,9282,16906,16914,16930,16962],
  .pay ⟨34,[0,0,0,3,3,3,3,4,4,8,14,4,4,8,14,16],12,26,[]⟩
]
noncomputable def out1 : List Frame := []
theorem check1 : run base page1 out0 = some out1 := by decide +kernel

noncomputable def pages : List (List Op) := [page0,page1]
theorem certified : Certified base pages :=
  ⟨by decide +kernel, .more check0 (.more check1 (.nil))⟩
end Heavy.AllLow.R_1055
