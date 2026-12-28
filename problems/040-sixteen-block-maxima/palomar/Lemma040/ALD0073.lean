module

public import Lemma040.Route

@[expose] public section

namespace Heavy.AllLow.R_73
set_option maxHeartbeats 6000000
set_option maxRecDepth 16384
noncomputable def base : List Nat := [5504,10880,41152,49920,52224,61440]

noncomputable def page0 : List Op := [
  .pay ⟨19,[0,0,0,0,0,0,0,10,5,5,5,5,5,5,5,5],4,15,[]⟩
]
noncomputable def out0 : List Frame := []
theorem check0 : run base page0 [initial] = some out0 := by decide +kernel

noncomputable def pages : List (List Op) := [page0]
theorem certified : Certified base pages :=
  ⟨by decide +kernel, .more check0 (.nil)⟩
end Heavy.AllLow.R_73
namespace Heavy.AllLow.R_74
set_option maxHeartbeats 6000000
set_option maxRecDepth 16384
noncomputable def base : List Nat := [5504,10880,49344,49920,52224,61440]

noncomputable def page0 : List Op := [
  .pay ⟨65,[0,0,0,0,0,0,12,26,13,13,13,13,13,13,25,25],14,51,[]⟩
]
noncomputable def out0 : List Frame := []
theorem check0 : run base page0 [initial] = some out0 := by decide +kernel

noncomputable def pages : List (List Op) := [page0]
theorem certified : Certified base pages :=
  ⟨by decide +kernel, .more check0 (.nil)⟩
end Heavy.AllLow.R_74
namespace Heavy.AllLow.R_75
set_option maxHeartbeats 6000000
set_option maxRecDepth 16384
noncomputable def base : List Nat := [5504,11392,21120,36352,51456,61440]

noncomputable def page0 : List Op := [
  .enter 6240,
  .pay ⟨88,[0,0,0,0,0,34,34,21,17,8,21,38,38,17,21,21],12,76,[]⟩,
  .image [0,1,2,3,5,4,6,7,8,9,10,11,12,13,14,15] [6240],
  .image [0,1,2,3,4,5,6,7,8,13,12,14,10,9,11,15] [6224,6240],
  .image [0,1,2,4,3,5,6,7,8,9,10,11,12,13,14,15] [6224,17488],
  .image [0,1,2,3,4,6,5,7,8,9,10,11,12,13,14,15] [6216,6224,17480,17488],
  .image [0,1,2,3,4,5,6,10,13,9,7,12,11,8,15,14] [17448,17456,17480,17488,17504],
  .image [0,1,3,2,4,5,6,7,8,9,10,11,12,13,14,15] [6184,6216,17448,17480,32936,32968],
  .image [0,2,1,3,4,5,6,7,8,9,10,11,12,13,14,15] [6180,6212,17444,17476,32932,32964],
  .image [0,1,2,3,5,4,6,7,8,9,10,11,12,13,14,15] [6178,6180,6184,17442,17444,17448,32930,32932,32936],
  .image [1,0,2,3,4,5,6,7,8,9,10,11,12,13,14,15] [6162,6178,6210,17426,17442,17474,32914,32930,32962],
  .image [0,1,2,4,3,5,6,7,8,9,10,11,12,13,14,15] [6161,6162,6164,17425,17426,17428,32913,32914,32916],
  .image [0,1,3,2,4,5,6,7,8,9,10,11,12,13,14,15] [6153,6154,17417,17418,32905,32906],
  .image [0,2,1,3,4,5,6,7,8,9,10,11,12,13,14,15] [6149,17413,32901],
  .enter 8968,
  .pay ⟨11,[0,0,0,3,0,0,0,3,3,3,3,3,3,3,3,3],2,9,[]⟩,
  .image [0,1,3,2,4,5,6,7,8,9,10,11,12,13,14,15] [8968],
  .image [0,2,1,3,4,5,6,7,8,9,10,11,12,13,14,15] [8964],
  .image [1,0,2,3,4,5,6,7,8,9,10,11,12,13,14,15] [8962],
  .image [0,1,2,4,3,5,6,7,8,9,10,11,12,13,14,15] [8968],
  .image [0,1,2,3,5,4,6,7,8,9,10,11,12,13,14,15] [8976],
  .image [0,1,2,3,4,6,5,7,8,9,10,11,12,13,14,15] [8992],
  .pay ⟨49,[0,0,0,0,0,0,0,15,10,10,15,15,15,10,15,15],19,40,[]⟩
]
noncomputable def out0 : List Frame := []
theorem check0 : run base page0 [initial] = some out0 := by decide +kernel

noncomputable def pages : List (List Op) := [page0]
theorem certified : Certified base pages :=
  ⟨by decide +kernel, .more check0 (.nil)⟩
end Heavy.AllLow.R_75
namespace Heavy.AllLow.R_76
set_option maxHeartbeats 6000000
set_option maxRecDepth 16384
noncomputable def base : List Nat := [5504,14400,25216,35584,52224,61440]

noncomputable def page0 : List Op := [
  .pay ⟨18,[0,0,0,0,0,0,5,5,5,5,5,5,5,5,5,5],3,15,[]⟩
]
noncomputable def out0 : List Frame := []
theorem check0 : run base page0 [initial] = some out0 := by decide +kernel

noncomputable def pages : List (List Op) := [page0]
theorem certified : Certified base pages :=
  ⟨by decide +kernel, .more check0 (.nil)⟩
end Heavy.AllLow.R_76
namespace Heavy.AllLow.R_77
set_option maxHeartbeats 6000000
set_option maxRecDepth 16384
noncomputable def base : List Nat := [5504,15360,25216,35584,52224,61440]

noncomputable def page0 : List Op := [
  .pay ⟨16,[0,0,0,0,0,0,0,3,3,3,5,5,5,5,5,5],3,13,[]⟩
]
noncomputable def out0 : List Frame := []
theorem check0 : run base page0 [initial] = some out0 := by decide +kernel

noncomputable def pages : List (List Op) := [page0]
theorem certified : Certified base pages :=
  ⟨by decide +kernel, .more check0 (.nil)⟩
end Heavy.AllLow.R_77
namespace Heavy.AllLow.R_78
set_option maxHeartbeats 6000000
set_option maxRecDepth 16384
noncomputable def base : List Nat := [5504,16736,25216,35584,52224,61440]

noncomputable def page0 : List Op := [
  .pay ⟨5,[0,0,0,0,0,1,1,1,2,1,1,1,1,1,2,2],1,4,[]⟩
]
noncomputable def out0 : List Frame := []
theorem check0 : run base page0 [initial] = some out0 := by decide +kernel

noncomputable def pages : List (List Op) := [page0]
theorem certified : Certified base pages :=
  ⟨by decide +kernel, .more check0 (.nil)⟩
end Heavy.AllLow.R_78
namespace Heavy.AllLow.R_79
set_option maxHeartbeats 6000000
set_option maxRecDepth 16384
noncomputable def base : List Nat := [5504,17216,25216,35584,52224,61440]

noncomputable def page0 : List Op := [
  .pay ⟨58,[0,0,0,0,0,0,11,14,22,22,11,11,11,11,22,19],14,44,[]⟩
]
noncomputable def out0 : List Frame := []
theorem check0 : run base page0 [initial] = some out0 := by decide +kernel

noncomputable def pages : List (List Op) := [page0]
theorem certified : Certified base pages :=
  ⟨by decide +kernel, .more check0 (.nil)⟩
end Heavy.AllLow.R_79
namespace Heavy.AllLow.R_80
set_option maxHeartbeats 6000000
set_option maxRecDepth 16384
noncomputable def base : List Nat := [5504,24768,35456,49920,52224,61440]

noncomputable def page0 : List Op := [
  .pay ⟨49,[0,0,0,0,0,0,9,19,10,9,10,9,10,18,18,18],12,37,[]⟩
]
noncomputable def out0 : List Frame := []
theorem check0 : run base page0 [initial] = some out0 := by decide +kernel

noncomputable def pages : List (List Op) := [page0]
theorem certified : Certified base pages :=
  ⟨by decide +kernel, .more check0 (.nil)⟩
end Heavy.AllLow.R_80
namespace Heavy.AllLow.R_81
set_option maxHeartbeats 6000000
set_option maxRecDepth 16384
noncomputable def base : List Nat := [5504,33440,35584,41152,52224,61440]

noncomputable def page0 : List Op := [
  .pay ⟨4,[0,0,0,0,0,0,1,1,1,1,1,1,1,1,1,2],1,3,[]⟩
]
noncomputable def out0 : List Frame := []
theorem check0 : run base page0 [initial] = some out0 := by decide +kernel

noncomputable def pages : List (List Op) := [page0]
theorem certified : Certified base pages :=
  ⟨by decide +kernel, .more check0 (.nil)⟩
end Heavy.AllLow.R_81
namespace Heavy.AllLow.R_82
set_option maxHeartbeats 6000000
set_option maxRecDepth 16384
noncomputable def base : List Nat := [5640,10768,33376,33664,52224,61440]

noncomputable def page0 : List Op := [
  .enter 16902,
  .enter 16901,
  .pay ⟨66,[8,8,16,13,14,11,11,11,11,25,14,14,14,14,17,23],0,61,[16899]⟩,
  .image [0,2,1,3,4,5,6,7,8,9,10,11,12,13,14,15] [16901],
  .enter 16913,
  .pay ⟨278,[60,28,28,56,60,35,35,35,35,102,60,60,60,60,92,106],0,250,[]⟩,
  .image [0,1,2,4,3,5,6,7,8,9,11,10,13,12,14,15] [16913],
  .enter 17153,
  .pay ⟨106,[13,13,13,22,22,18,18,18,31,41,22,22,22,22,26,36],0,98,[]⟩,
  .image [0,1,2,3,4,5,6,8,7,9,10,11,12,13,14,15] [17153],
  .image [0,1,2,3,4,7,8,5,6,9,10,11,12,13,14,15] [17025,17153],
  .enter 9729,
  .pay ⟨255,[50,31,31,34,40,34,34,34,34,87,75,47,59,81,72,100],0,224,[]⟩,
  .image [0,1,2,3,4,5,6,7,8,9,12,13,10,11,14,15] [9729],
  .enter 18945,
  .pay ⟨188,[20,29,29,40,39,30,30,30,30,68,40,51,48,39,49,60],0,176,[]⟩,
  .image [0,1,2,3,4,5,6,7,8,9,12,13,10,11,14,15] [18945],
  .image [0,1,2,4,3,5,6,7,8,9,11,10,13,12,14,15] [18945,25089],
  .pay ⟨5,[0,1,1,1,1,1,1,1,1,2,1,1,1,1,1,2],0,5,[5633,10753]⟩,
  .image [1,0,2,3,4,5,6,7,8,9,10,11,12,13,14,15] [16902],
  .image [0,2,1,3,4,5,6,7,8,9,10,11,12,13,14,15] [16901],
  .bundle [6304,6336,6432,6464] 6304 ⟨81,[0,0,0,5,13,12,12,12,12,30,29,25,17,13,24,36],15,66,[]⟩,
  .image [0,1,2,3,4,5,6,7,8,9,12,13,10,11,14,15] [6304,6336,6432,6464],
  .enter 32796,
  .pay ⟨56,[0,0,13,13,13,5,5,5,5,23,13,13,13,13,13,23],7,49,[33283]⟩,
  .image [0,2,1,3,4,5,6,7,8,9,10,11,12,13,14,15] [32796],
  .image [1,0,2,3,4,5,6,7,8,9,10,11,12,13,14,15] [32794],
  .bundle [16916,33300,49668] 16916 ⟨493,[0,0,84,82,84,75,75,75,75,241,85,84,85,84,87,237],90,403,[]⟩,
  .image [0,2,1,3,4,5,6,7,8,9,10,11,12,13,14,15] [16916,33300,49668],
  .image [0,1,2,4,3,5,6,7,8,9,11,10,13,12,14,15] [16914,16916,33298],
  .image [1,0,2,3,4,5,6,7,8,9,10,11,12,13,14,15] [16906,16914,33290,33298,49666],
  .enter 16944,
  .pay ⟨105,[0,0,0,14,24,31,7,7,7,49,21,21,21,21,31,42],25,87,[]⟩,
  .image [0,1,2,3,4,6,5,7,8,9,10,11,12,13,14,15] [16944],
  .image [0,1,2,3,4,7,8,5,6,9,10,11,12,13,14,15] [16944,16976],
  .image [0,1,2,4,3,5,6,7,8,9,11,10,13,12,14,15] [16944,16976,17040,17168],
  .enter 25089,
  .pay ⟨122,[19,0,0,19,19,19,19,19,19,57,26,25,20,38,26,45],20,102,[]⟩,
  .image [1,0,2,3,4,5,6,7,8,9,10,11,12,13,14,15] [25089],
  .image [0,1,2,3,4,5,6,7,8,9,12,13,10,11,14,15] [25089,25090],
  .image [0,1,2,4,3,5,6,7,8,9,11,10,13,12,14,15] [18945,18946,25089,25090],
  .image [0,2,1,3,4,5,6,7,8,9,10,11,12,13,14,15] [17922,18946,20994,25090],
  .enter 17028,
  .enter 9729,
  .pay ⟨292,[58,0,28,29,29,30,30,54,26,118,87,58,58,87,86,114],34,234,[17154]⟩,
  .image [1,0,2,3,4,5,6,7,8,9,10,11,12,13,14,15] [9729],
  .image [0,1,2,3,4,5,6,7,8,9,12,13,10,11,14,15] [9729,9730],
  .enter 16929,
  .pay ⟨174,[24,0,24,35,37,48,24,48,24,72,37,37,37,37,50,50],4,146,[]⟩,
  .image [0,1,2,3,4,6,5,7,8,9,10,11,12,13,14,15] [16929],
  .image [1,0,2,3,4,5,6,7,8,9,10,11,12,13,14,15] [16929,16961],
  .enter 17153,
  .pay ⟨6,[1,0,1,1,1,1,1,1,1,2,1,1,2,2,2,2],0,5,[]⟩,
  .image [1,0,2,3,4,5,6,7,8,9,10,11,12,13,14,15] [17153],
  .enter 33283,
  .pay ⟨109,[14,14,16,19,21,16,16,32,16,42,24,23,24,23,23,39],0,97,[]⟩,
  .enter 36884,
  .pay ⟨220,[0,0,42,22,42,25,25,42,42,89,36,47,73,42,56,81],33,187,[]⟩,
  .image [0,1,2,3,4,5,6,7,8,9,12,13,10,11,14,15] [36884],
  .image [0,1,2,4,3,5,6,7,8,9,11,10,13,12,14,15] [33812,36884],
  .bundle [10753,10754] 10753 ⟨1721,[201,201,313,325,223,274,274,386,274,672,362,424,362,424,350,585],74,1570,[]⟩,
  .image [0,1,2,4,3,5,6,7,8,9,11,10,13,12,14,15] [10753,10754],
  .pay ⟨172,[0,0,21,21,31,21,21,42,21,73,39,34,39,34,42,63],36,157,[]⟩,
  .image [0,1,2,3,4,5,6,8,7,9,10,11,12,13,14,15] [17028],
  .image [0,2,1,3,4,5,6,7,8,9,10,11,12,13,14,15] [17028,17156]
]
noncomputable def out0 : List Frame := [⟨[],[],[17924,18948,20996,25092,17921,17922,20993,20994,18945,18946,25090,25089,16936,16968,17032,17160,17040,17168,16976,16944,16905,16913,33289,33297,49665,16906,16908,33290,16914,33298,49666,16916,33300,49668,32793,32794,32796,9376,9408,9504,9536,6304,6336,6432,6464,16899,16901,16902],[17026,17154,17156,17028]⟩]
theorem check0 : run base page0 [initial] = some out0 := by decide +kernel

noncomputable def page1 : List Op := [
  .image [0,1,2,3,4,7,8,5,6,9,10,11,12,13,14,15] [17026,17028,17154,17156],
  .image [1,0,2,3,4,5,6,7,8,9,10,11,12,13,14,15] [16930,16962,17026,17154],
  .enter 17216,
  .pay ⟨179,[0,0,0,11,27,27,51,27,51,92,38,30,38,30,54,57],33,149,[32856,33048]⟩,
  .image [0,1,2,3,4,6,5,7,8,9,10,11,12,13,14,15] [17216],
  .image [0,1,2,3,4,5,6,8,7,9,10,11,12,13,14,15] [17184,17216],
  .enter 36884,
  .enter 33283,
  .pay ⟨385,[57,57,52,57,71,62,62,62,62,143,71,90,114,81,76,148],0,338,[]⟩,
  .enter 32856,
  .pay ⟨43,[0,0,0,9,9,0,9,9,9,18,9,9,9,9,9,18],7,36,[]⟩,
  .image [0,1,2,3,4,6,5,7,8,9,10,11,12,13,14,15] [32856],
  .image [0,1,2,3,4,7,8,5,6,9,10,11,12,13,14,15] [32824,32856],
  .enter 33346,
  .pay ⟨113,[0,16,18,18,18,16,32,16,16,50,18,27,27,18,18,50],11,86,[]⟩,
  .image [0,1,2,3,4,6,5,7,8,9,10,11,12,13,14,15] [33346],
  .image [1,0,2,3,4,5,6,7,8,9,10,11,12,13,14,15] [33314,33346],
  .image [0,1,2,3,4,7,8,5,6,9,10,11,12,13,14,15] [33313,33314,33345,33346],
  .bundle [34826,38914,38913,34825] 34826 ⟨282,[36,36,36,50,58,45,45,45,45,90,56,70,86,64,84,102],0,252,[]⟩,
  .bundle [34856,34888] 34856 ⟨299,[0,0,42,63,53,63,63,30,30,104,63,89,69,53,42,135],48,251,[]⟩,
  .image [0,1,2,3,4,7,8,5,6,9,10,11,12,13,14,15] [34856,34888],
  .bundle [33810,33812,33816,34306,41986,42000,50192,9744,17936,33286,40970,40984,41474,41988,41992,49176,58368,9732,16920,25104,40972,57352] 33810 ⟨5,[0,1,1,1,1,1,1,1,1,2,1,1,1,1,1,2],0,4,[]⟩,
  .image [1,0,2,3,4,5,6,7,8,9,10,11,12,13,14,15] [33286,33810,34306,40970,41474,41986],
  .bundle [35841,35842,35844,5633,45057,5634,45058] 5633 ⟨2587,[333,333,393,333,481,381,381,381,381,850,666,622,738,634,546,975],132,2323,[]⟩,
  .bundle [33872,33840,35904,42048,35872,42016] 33872 ⟨475,[0,0,36,61,111,75,75,48,48,184,97,111,133,111,72,195],108,415,[34828]⟩,
  .image [0,1,2,3,4,7,8,5,6,9,10,11,12,13,14,15] [33840,33872,35872,35904,42016,42048],
  .bundle [41032,41000] 41032 ⟨307,[0,0,42,57,61,57,57,33,33,109,57,76,84,61,42,132],57,277,[]⟩,
  .image [0,1,2,3,4,7,8,5,6,9,10,11,12,13,14,15] [41000,41032],
  .enter 6657,
  .pay ⟨65,[12,9,9,9,12,9,9,9,9,24,14,17,21,12,14,23],0,61,[34828]⟩,
  .image [1,0,2,3,4,5,6,7,8,9,10,11,12,13,14,15] [6657],
  .bundle [36881,36882] 36881 ⟨240,[30,30,30,40,60,38,38,38,38,86,42,59,72,59,61,78],3,219,[34828]⟩,
  .pay ⟨434,[0,0,73,73,79,46,46,46,46,171,79,105,126,79,79,171],111,422,[]⟩,
  .image [0,2,1,3,4,5,6,7,8,9,10,11,12,13,14,15] [36884],
  .image [0,1,2,3,4,5,6,7,8,9,12,13,10,11,14,15] [36882,36884],
  .image [0,1,2,4,3,5,6,7,8,9,11,10,13,12,14,15] [33810,33812,36882,36884],
  .image [1,0,2,3,4,5,6,7,8,9,10,11,12,13,14,15] [33810,34826,36882,40970],
  .enter 33286,
  .pay ⟨124,[0,18,18,18,18,18,18,18,18,54,27,27,27,27,18,54],16,108,[]⟩,
  .image [1,0,2,3,4,5,6,7,8,9,10,11,12,13,14,15] [33286],
  .image [0,2,1,3,4,5,6,7,8,9,10,11,12,13,14,15] [33285],
  .bundle [5633,5634,5636] 5633 ⟨98,[14,14,14,14,19,17,17,17,17,39,28,20,28,20,15,35],2,88,[16920]⟩,
  .image [0,1,2,4,3,5,6,7,8,9,11,10,13,12,14,15] [5633,5634,5636],
  .enter 32824,
  .pay ⟨37,[0,0,0,7,7,9,2,5,5,14,8,8,8,8,9,16],7,32,[]⟩,
  .image [0,1,2,3,4,6,5,7,8,9,10,11,12,13,14,15] [32824],
  .image [0,1,2,3,4,7,8,5,6,9,10,11,12,13,14,15] [32824,32856],
  .enter 9732,
  .pay ⟨31,[0,0,6,3,3,3,3,3,3,15,9,6,6,9,6,12],7,27,[]⟩,
  .image [0,2,1,3,4,5,6,7,8,9,10,11,12,13,14,15] [9732],
  .image [0,1,2,3,4,5,6,7,8,9,12,13,10,11,14,15] [9730,9732],
  .image [1,0,2,3,4,5,6,7,8,9,10,11,12,13,14,15] [6658,9730],
  .enter 16920,
  .pay ⟨111,[0,0,0,25,25,6,6,6,6,62,25,25,25,25,25,37],24,93,[]⟩,
  .bundle [40984,33816] 33816 ⟨72,[0,0,0,14,14,7,7,7,7,28,15,15,15,29,16,30],14,60,[]⟩,
  .image [0,1,2,3,4,5,6,7,8,9,12,13,10,11,14,15] [33816,40984],
  .bundle [5696,16992] 5696 ⟨24,[0,0,0,1,3,5,5,2,2,11,6,5,6,5,7,9],6,20,[]⟩,
  .image [0,1,2,4,3,7,8,5,6,9,11,10,13,12,14,15] [16992],
  .bundle [37008,33936,37136,34064] 37008 ⟨55,[0,0,0,7,9,6,6,9,9,22,13,12,13,12,9,24],15,49,[]⟩,
  .image [0,1,2,4,3,7,8,5,6,9,11,10,13,12,14,15] [33936,34064,37008,37136],
  .image [0,1,2,3,4,7,8,5,6,9,10,11,12,13,14,15] [33936,34064,34856,34888,37008,37136,41000,41032],
  .enter 38914,
  .pay ⟨29,[0,5,0,3,4,2,2,2,2,11,7,9,8,5,5,14],8,26,[]⟩
]
noncomputable def out1 : List Frame := [⟨[],[],[33840,33872,34952,35080,36912,36944,41096,41224,34856,34888,41000,41032,37008,33936,37136,34064,17280,5696,16992,36888,34840,40984,33816,16920,6657,9729,6658,6660,9730,9732,32920,33048,32856,32824,10753,10754,10756,5633,5634,5636,33283,33285,33286,33809,34825,36881,40969,34826,34828,40970,40972,33810,33812,36882,36884,17056,17088,17184,17216,16929,16961,17025,17153,16930,16932,16962,16964,17026,17154,17156,17028,17924,18948,20996,25092,17921,17922,20993,20994,18945,18946,25090,25089,16936,16968,17032,17160,17040,17168,16976,16944,16905,16913,33289,33297,49665,16906,16908,33290,16914,33298,49666,16916,33300,49668,32793,32794,32796,9376,9408,9504,9536,6304,6336,6432,6464,16899,16901,16902],[38914]⟩]
theorem check1 : run base page1 out0 = some out1 := by decide +kernel

noncomputable def page2 : List Op := [
  .image [1,0,2,3,4,5,6,7,8,9,10,11,12,13,14,15] [38914],
  .image [0,1,2,3,4,5,6,7,8,9,12,13,10,11,14,15] [38913,38914],
  .image [0,2,1,3,4,5,6,7,8,9,10,11,12,13,14,15] [38914,41986],
  .bundle [35842,35841,35844] 35842 ⟨19,[3,3,3,3,3,3,3,3,3,6,6,6,4,4,4,7],0,18,[49176]⟩,
  .image [0,1,2,3,4,5,6,7,8,9,12,13,10,11,14,15] [35841,35842,35844],
  .pay ⟨77,[0,0,0,9,9,8,8,8,8,34,17,17,17,17,16,32],27,74,[49176]⟩
]
noncomputable def out2 : List Frame := []
theorem check2 : run base page2 out1 = some out2 := by decide +kernel

noncomputable def pages : List (List Op) := [page0,page1,page2]
theorem certified : Certified base pages :=
  ⟨by decide +kernel, .more check0 (.more check1 (.more check2 (.nil)))⟩
end Heavy.AllLow.R_82
namespace Heavy.AllLow.R_83
set_option maxHeartbeats 6000000
set_option maxRecDepth 16384
noncomputable def base : List Nat := [5648,6240,6528,43520,52224,61440]

noncomputable def page0 : List Op := [
  .pay ⟨29,[0,0,0,0,5,3,3,6,6,5,5,9,14,9,9,9],6,23,[]⟩
]
noncomputable def out0 : List Frame := []
theorem check0 : run base page0 [initial] = some out0 := by decide +kernel

noncomputable def pages : List (List Op) := [page0]
theorem certified : Certified base pages :=
  ⟨by decide +kernel, .more check0 (.nil)⟩
end Heavy.AllLow.R_83
namespace Heavy.AllLow.R_84
set_option maxHeartbeats 6000000
set_option maxRecDepth 16384
noncomputable def base : List Nat := [5648,10784,17216,33664,52224,61440]

noncomputable def page0 : List Op := [
  .enter 6408,
  .pay ⟨226,[0,0,0,36,14,35,33,33,69,82,80,71,50,38,69,69],39,187,[]⟩,
  .image [0,1,3,2,4,5,6,7,8,9,10,11,12,13,14,15] [6408],
  .image [0,1,2,3,4,5,6,7,8,9,12,13,10,11,14,15] [6404,6408],
  .image [0,2,1,3,4,5,6,7,8,9,10,11,12,13,14,15] [6404,9476],
  .image [1,0,2,3,4,5,6,7,8,9,10,11,12,13,14,15] [6402,9474],
  .enter 32880,
  .pay ⟨26,[0,0,0,0,4,4,4,8,8,12,5,5,5,5,6,10],4,22,[]⟩,
  .image [0,1,2,3,4,5,7,6,8,9,10,11,12,13,15,14] [32880],
  .enter 33289,
  .enter 33286,
  .pay ⟨132,[18,18,18,18,23,25,21,18,39,51,29,28,29,28,30,45],0,117,[]⟩,
  .enter 5636,
  .pay ⟨265,[33,27,33,33,33,55,72,39,84,100,66,55,66,55,72,72],0,232,[]⟩,
  .image [0,2,1,3,4,5,6,7,8,9,10,11,12,13,14,15] [5636],
  .image [0,1,2,3,5,4,6,7,8,9,11,10,13,12,14,15] [5634,5636],
  .enter 33292,
  .pay ⟨110,[9,0,9,18,17,21,27,9,36,47,23,21,23,21,33,33],12,89,[]⟩,
  .image [3,1,2,0,4,5,6,7,8,9,10,11,12,13,14,15] [33292],
  .image [0,2,1,3,4,5,6,7,8,9,10,11,12,13,14,15] [33285,33292],
  .enter 9732,
  .pay ⟨70,[6,0,14,6,7,7,8,6,14,28,21,14,14,21,22,26],8,56,[]⟩,
  .image [0,2,1,3,4,5,6,7,8,9,10,11,12,13,14,15] [9732],
  .image [0,1,2,3,4,5,6,7,8,9,12,13,10,11,14,15] [9730,9732],
  .enter 16908,
  .pay ⟨174,[20,0,20,40,32,32,28,24,52,72,35,35,35,35,54,50],12,146,[]⟩,
  .image [3,1,2,0,4,5,6,7,8,9,10,11,12,13,14,15] [16908],
  .image [0,2,1,3,4,5,6,7,8,9,10,11,12,13,14,15] [16901,16908],
  .enter 16902,
  .pay ⟨105,[14,11,11,14,22,22,19,17,36,39,22,22,22,22,30,31],0,97,[]⟩,
  .pay ⟨542,[45,0,0,45,85,85,114,69,183,239,109,109,109,109,162,162],96,470,[]⟩,
  .image [1,0,2,3,4,5,6,7,8,9,10,11,12,13,14,15] [33289],
  .image [0,1,3,2,4,5,6,7,8,9,10,11,12,13,14,15] [33289,33290],
  .image [0,1,2,3,4,5,7,6,8,9,10,11,12,13,15,14] [33285,33286,33289,33290],
  .image [0,2,1,3,4,5,6,7,8,9,10,11,12,13,14,15] [16901,16906,33285,33290],
  .enter 6664,
  .pay ⟨152,[0,0,0,26,13,13,22,22,44,74,26,39,39,26,48,48],30,122,[]⟩,
  .image [0,1,3,2,4,5,6,7,8,9,10,11,12,13,14,15] [6664],
  .image [0,1,2,3,4,5,6,7,8,9,12,13,10,11,14,15] [6660,6664],
  .image [0,2,1,3,4,5,6,7,8,9,10,11,12,13,14,15] [6660,9732],
  .image [1,0,2,3,4,5,6,7,8,9,10,11,12,13,14,15] [6658,9730],
  .enter 5640,
  .enter 6336,
  .pay ⟨16,[0,0,0,0,3,3,4,4,4,6,3,5,5,3,4,4],2,14,[]⟩,
  .image [0,1,2,3,4,5,6,7,8,9,12,13,10,11,14,15] [6336],
  .pay ⟨280,[0,0,0,0,37,55,37,37,74,129,74,56,74,56,75,75],76,241,[]⟩,
  .image [0,1,3,2,4,5,6,7,8,9,10,11,12,13,14,15] [5640],
  .image [0,1,2,3,5,4,6,7,8,9,11,10,13,12,14,15] [5636,5640],
  .image [0,2,1,3,4,5,6,7,8,9,10,11,12,13,14,15] [5636,10756],
  .image [1,0,2,3,4,5,6,7,8,9,10,11,12,13,14,15] [5634,10754],
  .bundle [34896,6336] 34896 ⟨506,[0,0,0,0,81,62,81,162,162,224,81,131,120,89,108,189],93,413,[]⟩,
  .image [0,1,2,3,4,5,6,7,8,9,12,13,10,11,14,15] [6336,34896],
  .image [0,1,2,3,4,5,7,6,8,9,10,11,12,13,15,14] [34896,41040],
  .image [0,1,2,3,5,4,6,7,8,9,11,10,13,12,14,15] [18576,24720,34896,41040],
  .pay ⟨100,[0,0,0,0,14,14,16,16,32,44,21,21,21,21,30,30],26,88,[]⟩
]
noncomputable def out0 : List Frame := []
theorem check0 : run base page0 [initial] = some out0 := by decide +kernel

noncomputable def pages : List (List Op) := [page0]
theorem certified : Certified base pages :=
  ⟨by decide +kernel, .more check0 (.nil)⟩
end Heavy.AllLow.R_84
namespace Heavy.AllLow.R_85
set_option maxHeartbeats 6000000
set_option maxRecDepth 16384
noncomputable def base : List Nat := [5648,34176,36960,43520,52224,61440]

noncomputable def page0 : List Op := [
  .pay ⟨69,[0,0,0,0,2,2,2,2,2,21,23,19,23,19,19,42],25,44,[]⟩
]
noncomputable def out0 : List Frame := []
theorem check0 : run base page0 [initial] = some out0 := by decide +kernel

noncomputable def pages : List (List Op) := [page0]
theorem certified : Certified base pages :=
  ⟨by decide +kernel, .more check0 (.nil)⟩
end Heavy.AllLow.R_85
namespace Heavy.AllLow.R_86
set_option maxHeartbeats 6000000
set_option maxRecDepth 16384
noncomputable def base : List Nat := [5664,5696,35456,41728,52224,61440]

noncomputable def page0 : List Op := [
  .enter 32880,
  .pay ⟨54,[0,0,0,0,10,10,10,3,4,17,17,10,17,11,14,24],13,41,[]⟩,
  .image [0,1,2,4,3,5,6,7,8,9,10,11,12,13,14,15] [32880],
  .image [0,1,3,2,4,5,6,7,8,9,10,11,12,13,14,15] [32872],
  .image [0,2,1,3,4,5,6,7,8,9,10,11,12,13,14,15] [32868],
  .image [1,0,2,3,4,5,6,7,8,9,10,11,12,13,14,15] [32866],
  .enter 6416,
  .pay ⟨119,[0,0,0,0,19,13,13,9,19,35,26,28,45,38,38,47],27,92,[]⟩,
  .image [0,1,2,4,3,5,6,7,8,9,10,11,12,13,14,15] [6416],
  .image [0,1,2,3,4,5,6,8,7,9,12,13,10,11,14,15] [6408,6416],
  .image [0,1,3,2,4,5,6,7,8,9,10,11,12,13,14,15] [6408,9352],
  .image [0,2,1,3,4,5,6,7,8,9,10,11,12,13,14,15] [6404,9348],
  .image [1,0,2,3,4,5,6,7,8,9,10,11,12,13,14,15] [6402,9346],
  .enter 16920,
  .pay ⟨444,[0,0,0,60,60,0,90,3,59,152,202,115,90,59,172,174],120,324,[]⟩,
  .image [0,1,3,2,4,5,6,7,8,9,10,11,12,13,14,15] [16920],
  .image [0,2,1,3,4,5,6,7,8,9,10,11,12,13,14,15] [16916],
  .image [0,1,2,4,3,5,6,7,8,9,10,11,12,13,14,15] [16914,16916],
  .image [1,0,2,3,4,5,6,7,8,9,10,11,12,13,14,15] [16906,16914],
  .image [0,1,3,2,4,5,6,7,8,9,10,11,12,13,14,15] [16905,16906],
  .image [0,2,1,3,4,5,6,7,8,9,10,11,12,13,14,15] [16901],
  .pay ⟨93,[0,0,0,0,0,10,10,10,10,40,30,20,30,20,20,40],33,70,[10336]⟩
]
noncomputable def out0 : List Frame := []
theorem check0 : run base page0 [initial] = some out0 := by decide +kernel

noncomputable def pages : List (List Op) := [page0]
theorem certified : Certified base pages :=
  ⟨by decide +kernel, .more check0 (.nil)⟩
end Heavy.AllLow.R_86
namespace Heavy.AllLow.R_87
set_option maxHeartbeats 6000000
set_option maxRecDepth 16384
noncomputable def base : List Nat := [5664,6464,6528,43520,52224,61440]

noncomputable def page0 : List Op := [
  .pay ⟨91,[0,0,0,0,0,16,0,27,27,16,16,27,43,27,27,27],21,70,[]⟩
]
noncomputable def out0 : List Frame := []
theorem check0 : run base page0 [initial] = some out0 := by decide +kernel

noncomputable def pages : List (List Op) := [page0]
theorem certified : Certified base pages :=
  ⟨by decide +kernel, .more check0 (.nil)⟩
end Heavy.AllLow.R_87
namespace Heavy.AllLow.R_88
set_option maxHeartbeats 6000000
set_option maxRecDepth 16384
noncomputable def base : List Nat := [5664,6464,37248,43520,52224,61440]

noncomputable def page0 : List Op := [
  .pay ⟨91,[0,0,0,0,0,16,27,0,27,16,16,27,43,27,27,27],21,70,[]⟩
]
noncomputable def out0 : List Frame := []
theorem check0 : run base page0 [initial] = some out0 := by decide +kernel

noncomputable def pages : List (List Op) := [page0]
theorem certified : Certified base pages :=
  ⟨by decide +kernel, .more check0 (.nil)⟩
end Heavy.AllLow.R_88
namespace Heavy.AllLow.R_89
set_option maxHeartbeats 6000000
set_option maxRecDepth 16384
noncomputable def base : List Nat := [5664,10816,10880,49920,52224,61440]

noncomputable def page0 : List Op := [
  .pay ⟨286,[0,0,0,0,0,55,33,33,105,121,55,66,55,66,105,105],60,226,[]⟩
]
noncomputable def out0 : List Frame := []
theorem check0 : run base page0 [initial] = some out0 := by decide +kernel

noncomputable def pages : List (List Op) := [page0]
theorem certified : Certified base pages :=
  ⟨by decide +kernel, .more check0 (.nil)⟩
end Heavy.AllLow.R_89
namespace Heavy.AllLow.R_90
set_option maxHeartbeats 6000000
set_option maxRecDepth 16384
noncomputable def base : List Nat := [5664,10816,25216,35584,52224,61440]

noncomputable def page0 : List Op := [
  .pay ⟨91,[0,0,0,0,0,16,0,27,27,43,16,27,16,27,27,27],21,70,[]⟩
]
noncomputable def out0 : List Frame := []
theorem check0 : run base page0 [initial] = some out0 := by decide +kernel

noncomputable def pages : List (List Op) := [page0]
theorem certified : Certified base pages :=
  ⟨by decide +kernel, .more check0 (.nil)⟩
end Heavy.AllLow.R_90
namespace Heavy.AllLow.R_91
set_option maxHeartbeats 6000000
set_option maxRecDepth 16384
noncomputable def base : List Nat := [5664,14464,19712,25152,36352,61440]

noncomputable def page0 : List Op := [
  .pay ⟨13,[0,0,0,0,0,2,2,2,2,4,4,4,4,6,4,2],3,10,[]⟩
]
noncomputable def out0 : List Frame := []
theorem check0 : run base page0 [initial] = some out0 := by decide +kernel

noncomputable def pages : List (List Op) := [page0]
theorem certified : Certified base pages :=
  ⟨by decide +kernel, .more check0 (.nil)⟩
end Heavy.AllLow.R_91
namespace Heavy.AllLow.R_92
set_option maxHeartbeats 6000000
set_option maxRecDepth 16384
noncomputable def base : List Nat := [5664,14464,25152,35584,52224,61440]

noncomputable def page0 : List Op := [
  .pay ⟨9,[0,0,0,0,0,1,1,2,1,2,3,3,3,3,3,3],2,7,[]⟩
]
noncomputable def out0 : List Frame := []
theorem check0 : run base page0 [initial] = some out0 := by decide +kernel

noncomputable def pages : List (List Op) := [page0]
theorem certified : Certified base pages :=
  ⟨by decide +kernel, .more check0 (.nil)⟩
end Heavy.AllLow.R_92
namespace Heavy.AllLow.R_93
set_option maxHeartbeats 6000000
set_option maxRecDepth 16384
noncomputable def base : List Nat := [5664,20800,25216,35584,52224,61440]

noncomputable def page0 : List Op := [
  .pay ⟨55,[0,0,0,0,0,7,6,15,15,22,13,15,13,15,21,15],12,43,[]⟩
]
noncomputable def out0 : List Frame := []
theorem check0 : run base page0 [initial] = some out0 := by decide +kernel

noncomputable def pages : List (List Op) := [page0]
theorem certified : Certified base pages :=
  ⟨by decide +kernel, .more check0 (.nil)⟩
end Heavy.AllLow.R_93
namespace Heavy.AllLow.R_94
set_option maxHeartbeats 6000000
set_option maxRecDepth 16384
noncomputable def base : List Nat := [5664,25216,35584,37056,52224,61440]

noncomputable def page0 : List Op := [
  .pay ⟨122,[0,0,0,0,0,17,27,27,27,44,17,27,44,27,27,54],24,98,[]⟩
]
noncomputable def out0 : List Frame := []
theorem check0 : run base page0 [initial] = some out0 := by decide +kernel

noncomputable def pages : List (List Op) := [page0]
theorem certified : Certified base pages :=
  ⟨by decide +kernel, .more check0 (.nil)⟩
end Heavy.AllLow.R_94
namespace Heavy.AllLow.R_95
set_option maxHeartbeats 6000000
set_option maxRecDepth 16384
noncomputable def base : List Nat := [5696,6192,37248,43520,52224,61440]

noncomputable def page0 : List Op := [
  .pay ⟨94,[0,0,0,0,30,30,16,9,9,16,16,30,46,21,21,30],18,76,[]⟩
]
noncomputable def out0 : List Frame := []
theorem check0 : run base page0 [initial] = some out0 := by decide +kernel

noncomputable def pages : List (List Op) := [page0]
theorem certified : Certified base pages :=
  ⟨by decide +kernel, .more check0 (.nil)⟩
end Heavy.AllLow.R_95
namespace Heavy.AllLow.R_96
set_option maxHeartbeats 6000000
set_option maxRecDepth 16384
noncomputable def base : List Nat := [5696,6432,10880,49920,52224,61440]

noncomputable def page0 : List Op := [
  .pay ⟨59,[0,0,0,0,0,4,11,11,25,22,11,15,15,11,21,21],12,47,[]⟩
]
noncomputable def out0 : List Frame := []
theorem check0 : run base page0 [initial] = some out0 := by decide +kernel

noncomputable def pages : List (List Op) := [page0]
theorem certified : Certified base pages :=
  ⟨by decide +kernel, .more check0 (.nil)⟩
end Heavy.AllLow.R_96
namespace Heavy.AllLow.R_97
set_option maxHeartbeats 6000000
set_option maxRecDepth 16384
noncomputable def base : List Nat := [5696,6432,35456,41728,52224,61440]

noncomputable def page0 : List Op := [
  .pay ⟨167,[0,0,0,0,0,31,31,12,31,43,31,43,62,57,57,69],36,131,[]⟩
]
noncomputable def out0 : List Frame := []
theorem check0 : run base page0 [initial] = some out0 := by decide +kernel

noncomputable def pages : List (List Op) := [page0]
theorem certified : Certified base pages :=
  ⟨by decide +kernel, .more check0 (.nil)⟩
end Heavy.AllLow.R_97
namespace Heavy.AllLow.R_98
set_option maxHeartbeats 6000000
set_option maxRecDepth 16384
noncomputable def base : List Nat := [5696,6464,35456,41728,52224,61440]

noncomputable def page0 : List Op := [
  .pay ⟨39,[0,0,0,0,0,0,10,0,10,10,10,10,10,10,10,20],9,30,[]⟩
]
noncomputable def out0 : List Frame := []
theorem check0 : run base page0 [initial] = some out0 := by decide +kernel

noncomputable def pages : List (List Op) := [page0]
theorem certified : Certified base pages :=
  ⟨by decide +kernel, .more check0 (.nil)⟩
end Heavy.AllLow.R_98
namespace Heavy.AllLow.R_99
set_option maxHeartbeats 6000000
set_option maxRecDepth 16384
noncomputable def base : List Nat := [5696,6528,9600,43520,52224,61440]

noncomputable def page0 : List Op := [
  .pay ⟨18,[0,0,0,0,0,0,5,5,5,5,5,5,5,5,5,5],3,15,[]⟩
]
noncomputable def out0 : List Frame := []
theorem check0 : run base page0 [initial] = some out0 := by decide +kernel

noncomputable def pages : List (List Op) := [page0]
theorem certified : Certified base pages :=
  ⟨by decide +kernel, .more check0 (.nil)⟩
end Heavy.AllLow.R_99
namespace Heavy.AllLow.R_100
set_option maxHeartbeats 6000000
set_option maxRecDepth 16384
noncomputable def base : List Nat := [5696,6528,33216,43520,52224,61440]

noncomputable def page0 : List Op := [
  .pay ⟨442,[0,0,0,0,0,0,91,90,90,88,88,87,175,168,168,171],96,346,[]⟩
]
noncomputable def out0 : List Frame := []
theorem check0 : run base page0 [initial] = some out0 := by decide +kernel

noncomputable def pages : List (List Op) := [page0]
theorem certified : Certified base pages :=
  ⟨by decide +kernel, .more check0 (.nil)⟩
end Heavy.AllLow.R_100
namespace Heavy.AllLow.R_101
set_option maxHeartbeats 6000000
set_option maxRecDepth 16384
noncomputable def base : List Nat := [5696,9504,25216,35584,52224,61440]

noncomputable def page0 : List Op := [
  .pay ⟨74,[0,0,0,0,0,14,15,6,14,18,26,24,15,20,30,27],15,59,[]⟩
]
noncomputable def out0 : List Frame := []
theorem check0 : run base page0 [initial] = some out0 := by decide +kernel

noncomputable def pages : List (List Op) := [page0]
theorem certified : Certified base pages :=
  ⟨by decide +kernel, .more check0 (.nil)⟩
end Heavy.AllLow.R_101
namespace Heavy.AllLow.R_102
set_option maxHeartbeats 6000000
set_option maxRecDepth 16384
noncomputable def base : List Nat := [5696,9504,37248,43520,52224,61440]

noncomputable def page0 : List Op := [
  .pay ⟨329,[0,0,0,0,0,69,29,6,75,98,98,69,104,138,69,144],87,242,[]⟩
]
noncomputable def out0 : List Frame := []
theorem check0 : run base page0 [initial] = some out0 := by decide +kernel

noncomputable def pages : List (List Op) := [page0]
theorem certified : Certified base pages :=
  ⟨by decide +kernel, .more check0 (.nil)⟩
end Heavy.AllLow.R_102
namespace Heavy.AllLow.R_103
set_option maxHeartbeats 6000000
set_option maxRecDepth 16384
noncomputable def base : List Nat := [5696,9600,37248,43520,52224,61440]

noncomputable def page0 : List Op := [
  .pay ⟨13,[0,0,0,0,0,0,1,3,3,4,4,3,4,3,3,6],3,10,[]⟩
]
noncomputable def out0 : List Frame := []
theorem check0 : run base page0 [initial] = some out0 := by decide +kernel

noncomputable def pages : List (List Op) := [page0]
theorem certified : Certified base pages :=
  ⟨by decide +kernel, .more check0 (.nil)⟩
end Heavy.AllLow.R_103
namespace Heavy.AllLow.R_104
set_option maxHeartbeats 6000000
set_option maxRecDepth 16384
noncomputable def base : List Nat := [5696,10336,25216,35584,52224,61440]

noncomputable def page0 : List Op := [
  .pay ⟨43,[0,0,0,0,0,3,10,12,12,19,7,15,7,15,12,12],9,34,[]⟩
]
noncomputable def out0 : List Frame := []
theorem check0 : run base page0 [initial] = some out0 := by decide +kernel

noncomputable def pages : List (List Op) := [page0]
theorem certified : Certified base pages :=
  ⟨by decide +kernel, .more check0 (.nil)⟩
end Heavy.AllLow.R_104
