module

public import Lemma040.Route

@[expose] public section

namespace Heavy.AllLow.R_697
set_option maxHeartbeats 6000000
set_option maxRecDepth 16384
noncomputable def base : List Nat := [9600,16664,33120,50688,59392,61440]

noncomputable def page0 : List Op := [
  .bundle [16645,16643,16646,17153,33029,8961,8964,17154,33027,33030,33537,49281,8962,33538,49282] 16645 ⟨37,[6,6,6,6,6,6,6,6,12,6,6,6,7,13,13,13],0,31,[]⟩,
  .enter 16660,
  .enter 16545,
  .pay ⟨129,[13,5,13,13,26,26,13,30,39,30,30,13,17,30,51,51],17,99,[]⟩,
  .image [0,1,2,3,4,6,5,7,8,9,10,11,12,13,14,15] [16545],
  .image [1,0,2,3,4,5,6,7,8,9,10,11,12,13,14,15] [16545,16577],
  .bundle [16548,16560,16592] 16548 ⟨145,[0,0,25,12,37,25,25,33,46,24,33,12,12,33,61,49],26,119,[]⟩,
  .enter 32908,
  .pay ⟨64,[7,7,12,12,12,10,10,14,22,14,14,7,7,14,24,22],2,55,[]⟩,
  .enter 6912,
  .pay ⟨261,[0,0,21,21,42,35,35,35,106,50,35,50,50,85,92,85],49,212,[]⟩,
  .enter 7424,
  .pay ⟨526,[0,0,9,56,65,62,62,71,198,71,142,71,71,142,207,204],115,411,[]⟩,
  .bundle [17474,17442,24642,24610] 17474 ⟨32,[0,3,3,3,6,5,5,6,11,6,9,3,3,9,12,11],6,26,[]⟩,
  .image [1,0,2,3,4,5,6,7,8,9,10,11,12,13,14,15] [17442,17474],
  .bundle [8784,8752] 8784 ⟨32,[3,3,3,4,7,6,6,7,10,7,7,3,7,10,11,10],2,27,[]⟩,
  .bundle [32914,37122,37121,32913,20738,20737] 32914 ⟨272,[33,33,33,33,66,44,44,63,83,57,63,33,57,63,90,101],9,230,[]⟩,
  .image [0,1,2,3,4,5,6,7,8,9,10,12,11,13,14,15] [20737,20738,37121,37122],
  .bundle [9296,9264] 9296 ⟨77,[0,0,0,13,13,13,13,25,26,12,25,2,10,25,25,25],14,63,[]⟩,
  .enter 33804,
  .pay ⟨325,[0,0,54,54,60,40,40,57,100,57,111,17,34,57,111,145],63,262,[]⟩,
  .enter 9473,
  .enter 40972,
  .pay ⟨364,[42,42,75,75,93,58,58,66,133,66,66,42,42,99,117,115],6,316,[]⟩,
  .bundle [33034,33033] 33034 ⟨142,[22,22,22,24,24,24,24,25,48,25,25,22,22,44,46,46],3,117,[]⟩,
  .enter 33809,
  .pay ⟨45,[12,6,6,6,12,8,8,6,14,6,12,6,7,13,13,15],0,39,[]⟩,
  .enter 33810,
  .pay ⟨401,[42,42,42,42,84,56,56,63,140,72,114,42,42,84,135,149],63,347,[]⟩,
  .pay ⟨859,[0,0,69,69,138,115,115,150,298,126,171,69,126,240,354,331],240,709,[]⟩,
  .image [1,0,2,3,4,5,6,7,8,9,10,11,12,13,14,15] [9473],
  .enter 40972,
  .pay ⟨100,[12,12,21,21,27,16,16,18,37,18,18,12,12,27,33,31],0,88,[]⟩,
  .enter 33810,
  .pay ⟨194,[21,24,21,21,42,27,27,30,66,33,54,21,23,44,65,74],27,167,[]⟩,
  .image [1,0,2,3,4,5,6,7,8,9,10,11,12,13,14,15] [33810],
  .pay ⟨481,[0,0,27,51,78,69,69,100,154,93,100,27,93,127,198,189],114,394,[]⟩,
  .image [0,1,2,4,3,5,6,7,8,9,10,11,12,13,14,15] [16660],
  .image [0,2,1,3,4,5,6,7,8,9,10,11,12,13,14,15] [16652,16660],
  .image [0,1,2,5,6,3,4,7,8,9,10,11,12,13,15,14] [16650,16658],
  .image [1,0,2,3,4,5,6,7,8,9,10,11,12,13,14,15] [16650,16658,33058,33090],
  .enter 32916,
  .enter 8752,
  .pay ⟨389,[24,24,42,38,89,75,66,75,113,75,75,24,93,126,149,135],42,323,[]⟩,
  .image [0,1,2,3,4,6,5,7,8,9,10,11,12,13,14,15] [8752],
  .bundle [33810,32914,33809,32913] 33810 ⟨45,[6,6,6,6,12,8,8,12,14,6,12,6,7,13,13,15],0,39,[]⟩,
  .bundle [16546,16545] 16546 ⟨65,[8,8,8,9,16,16,9,16,17,15,16,8,8,16,23,23],1,56,[]⟩
]
noncomputable def out0 : List Frame := [⟨[32916],[],[33810,32914,33809,32913,8784,8752,16649,16657,33057,33089,33058,33090,16650,16658,16652,16660,16645,16643,16646,17153,33029,8961,8964,17154,33027,33030,33537,49281,8962,33538,49282],[16546,16545]⟩,⟨[],[],[16649,16657,33057,33089,33058,33090,16650,16658,16652,16660,16645,16643,16646,17153,33029,8961,8964,17154,33027,33030,33537,49281,8962,33538,49282],[32916]⟩]
theorem check0 : run base page0 [initial] = some out0 := by decide +kernel

noncomputable def page1 : List Op := [
  .image [0,1,2,3,4,6,5,7,8,9,10,11,12,13,14,15] [16545,16546],
  .enter 32905,
  .pay ⟨22,[3,2,3,4,4,4,4,5,6,5,5,3,3,6,8,8],0,19,[]⟩,
  .image [1,0,2,3,4,5,6,7,8,9,10,11,12,13,14,15] [32905],
  .enter 33801,
  .pay ⟨78,[11,4,11,15,15,15,15,15,19,11,22,11,11,22,29,29],4,63,[]⟩,
  .image [1,0,2,3,4,5,6,7,8,9,10,11,12,13,14,15] [33801],
  .bundle [40969,40970] 40969 ⟨391,[54,54,57,72,75,73,73,75,109,57,75,57,57,132,135,136],0,340,[]⟩,
  .enter 33033,
  .pay ⟨628,[105,51,105,105,105,97,97,132,202,132,132,81,81,162,216,232],27,550,[]⟩,
  .image [1,0,2,3,4,5,6,7,8,9,10,11,12,13,14,15] [33033],
  .bundle [9264,9296] 9264 ⟨506,[0,0,39,57,96,83,83,96,140,78,135,39,39,135,213,200],114,431,[]⟩,
  .bundle [37121,35073] 35073 ⟨277,[42,24,42,28,70,42,42,63,88,45,63,42,45,63,91,105],15,238,[]⟩,
  .image [1,0,2,3,4,5,6,7,8,9,10,11,12,13,14,15] [35073,37121],
  .bundle [24612,24644] 24612 ⟨26,[0,0,3,2,5,4,4,5,8,3,5,0,6,8,11,10],6,20,[]⟩,
  .enter 40972,
  .pay ⟨16,[0,0,3,3,3,2,2,3,5,3,3,1,1,5,5,7],3,13,[]⟩,
  .enter 9476,
  .pay ⟨586,[0,0,93,52,145,72,72,93,187,90,153,18,72,153,202,255],126,460,[]⟩,
  .bundle [40977,41032] 40977 ⟨262,[27,21,36,42,63,49,49,57,70,36,57,36,36,78,87,94],21,229,[]⟩,
  .image [1,0,2,3,4,5,6,7,8,9,10,11,12,13,14,15] [40977],
  .enter 16548,
  .pay ⟨853,[0,0,114,114,171,171,114,247,247,183,202,69,69,157,321,321],171,751,[]⟩,
  .image [0,1,2,3,4,6,5,7,8,9,10,11,12,13,14,15] [16548],
  .enter 32908,
  .pay ⟨232,[6,24,39,39,39,34,34,63,73,48,48,24,24,48,81,91],24,202,[]⟩,
  .enter 33804,
  .pay ⟨97,[0,0,18,18,18,12,12,18,30,6,24,6,19,25,31,43],18,79,[]⟩,
  .enter 17476,
  .pay ⟨917,[0,0,105,71,176,141,141,177,281,213,282,54,54,177,389,354],210,761,[32968]⟩,
  .image [0,1,2,3,4,6,5,7,8,9,10,11,12,13,14,15] [17476],
  .pay ⟨829,[0,0,45,102,147,117,117,181,253,147,181,90,90,214,327,342],204,715,[]⟩,
  .image [0,1,2,4,3,5,6,7,8,9,10,11,12,13,14,15] [32916],
  .image [0,2,1,3,4,5,6,7,8,9,10,11,12,13,14,15] [32908,32916],
  .image [0,1,2,5,6,3,4,7,8,9,10,11,12,13,15,14] [32906,32908,32914,32916],
  .image [1,0,2,3,4,5,6,7,8,9,10,11,12,13,14,15] [16546,16578,32906,32914],
  .enter 17476,
  .enter 8784,
  .pay ⟨317,[0,0,39,26,65,39,78,57,104,57,96,3,54,96,122,96],60,257,[]⟩,
  .image [0,1,2,4,3,5,6,7,8,9,10,11,12,13,14,15] [8784],
  .enter 24610,
  .pay ⟨656,[63,87,87,126,126,134,134,102,173,90,177,90,90,204,231,215],39,557,[]⟩,
  .image [1,0,2,3,4,5,6,7,8,9,10,11,12,13,14,15] [24610],
  .bundle [33801,33802,33809,33810] 33801 ⟨158,[23,23,23,32,32,32,32,25,41,23,46,23,23,46,53,53],2,140,[7424]⟩,
  .enter 24642,
  .pay ⟨159,[7,19,19,26,26,26,38,26,45,19,38,19,19,50,62,50],19,133,[]⟩,
  .image [1,0,2,3,4,5,6,7,8,9,10,11,12,13,14,15] [24642],
  .enter 20640,
  .pay ⟨193,[0,0,36,24,24,36,36,37,60,13,49,13,36,49,85,61],35,158,[]⟩,
  .image [0,1,2,3,4,5,6,7,8,9,10,12,11,13,14,15] [20640],
  .enter 17442,
  .pay ⟨1184,[0,129,129,165,165,215,215,165,380,108,366,108,108,345,474,374],222,962,[]⟩,
  .image [1,0,2,3,4,5,6,7,8,9,10,11,12,13,14,15] [17442],
  .bundle [16552,16560] 16552 ⟨476,[24,24,39,111,111,92,92,87,140,39,102,54,54,147,186,152],63,404,[]⟩
]
noncomputable def out1 : List Frame := [⟨[17476],[],[17441,17442,18592,20640,24641,24642,33801,33802,33809,33810,24609,24610,8776,8784,16545,16577,32905,32913,16546,16548,16578,16580,32906,32914,32908,32916,16649,16657,33057,33089,33058,33090,16650,16658,16652,16660,16645,16643,16646,17153,33029,8961,8964,17154,33027,33030,33537,49281,8962,33538,49282],[16552,16560]⟩,⟨[],[],[16545,16577,32905,32913,16546,16548,16578,16580,32906,32914,32908,32916,16649,16657,33057,33089,33058,33090,16650,16658,16652,16660,16645,16643,16646,17153,33029,8961,8964,17154,33027,33030,33537,49281,8962,33538,49282],[17476]⟩]
theorem check1 : run base page1 out0 = some out1 := by decide +kernel

noncomputable def page2 : List Op := [
  .bundle [40972,40980] 40972 ⟨17,[0,0,3,3,3,3,3,2,5,3,5,0,3,5,6,6],3,14,[]⟩,
  .enter 33804,
  .pay ⟨203,[0,0,35,36,33,33,36,29,66,29,64,3,32,64,68,68],38,166,[7424]⟩,
  .image [0,1,2,4,3,5,6,7,8,9,10,11,12,13,14,15] [33804],
  .enter 7424,
  .pay ⟨18,[0,0,0,2,2,2,2,2,7,2,5,3,3,5,7,7],4,14,[]⟩,
  .bundle [9288,9296] 9288 ⟨977,[0,0,96,167,167,135,231,195,302,78,309,78,78,291,341,309],210,845,[]⟩,
  .enter 17474,
  .pay ⟨2867,[249,333,333,526,526,498,666,498,775,411,828,383,383,766,1040,928],249,2447,[]⟩,
  .image [1,0,2,3,4,5,6,7,8,9,10,11,12,13,14,15] [17474],
  .bundle [17444,16676] 16676 ⟨439,[0,0,78,52,52,78,78,75,136,69,153,23,46,75,199,147],87,358,[]⟩,
  .bundle [9256,9264] 9256 ⟨75,[5,5,5,14,14,14,14,18,23,10,24,5,9,23,24,24],9,66,[]⟩,
  .pay ⟨365,[0,0,0,49,49,49,49,72,122,48,72,48,48,120,145,145],99,314,[]⟩,
  .image [0,1,2,3,4,6,5,7,8,9,10,11,12,13,14,15] [17476],
  .image [0,2,1,3,4,5,6,7,8,9,10,11,12,13,14,15] [17444,17476],
  .image [0,1,2,5,6,3,4,7,8,9,10,11,12,13,15,14] [17442,17444,17474,17476],
  .image [1,0,2,3,4,5,6,7,8,9,10,11,12,13,14,15] [17442,17474,33802,33810],
  .enter 8784,
  .enter 9256,
  .pay ⟨79,[0,0,0,17,17,17,17,8,25,17,25,4,4,25,25,25],12,67,[]⟩,
  .enter 6912,
  .pay ⟨46,[0,0,0,7,7,7,7,7,16,9,7,9,9,16,16,16],7,39,[]⟩,
  .pay ⟨45,[0,0,0,5,9,5,9,8,14,8,8,4,8,16,17,17],11,38,[8744]⟩,
  .image [0,1,2,4,3,5,6,7,8,9,10,11,12,13,14,15] [8784],
  .image [0,1,2,3,4,6,5,7,8,9,10,11,12,13,14,15] [8776,8784],
  .enter 6912,
  .pay ⟨49,[0,0,0,5,5,5,5,5,22,12,5,12,12,17,17,17],10,39,[]⟩,
  .bundle [9264,9256,9296,9288] 9264 ⟨58,[0,0,0,10,10,10,10,15,20,5,15,5,5,20,20,20],13,50,[7424]⟩,
  .pay ⟨185,[0,0,0,25,25,25,25,36,62,24,36,24,24,60,73,73],51,158,[7424]⟩
]
noncomputable def out2 : List Frame := []
theorem check2 : run base page2 out1 = some out2 := by decide +kernel

noncomputable def pages : List (List Op) := [page0,page1,page2]
theorem certified : Certified base pages :=
  ⟨by decide +kernel, .more check0 (.more check1 (.more check2 (.nil)))⟩
end Heavy.AllLow.R_697
namespace Heavy.AllLow.R_698
set_option maxHeartbeats 6000000
set_option maxRecDepth 16384
noncomputable def base : List Nat := [9600,16688,33216,50688,59392,61440]

noncomputable def page0 : List Op := [
  .pay ⟨329,[0,0,0,0,29,29,69,75,104,69,75,0,69,75,167,138],87,242,[]⟩
]
noncomputable def out0 : List Frame := []
theorem check0 : run base page0 [initial] = some out0 := by decide +kernel

noncomputable def pages : List (List Op) := [page0]
theorem certified : Certified base pages :=
  ⟨by decide +kernel, .more check0 (.nil)⟩
end Heavy.AllLow.R_698
namespace Heavy.AllLow.R_699
set_option maxHeartbeats 6000000
set_option maxRecDepth 16384
noncomputable def base : List Nat := [9600,17216,37248,43520,52224,61440]

noncomputable def page0 : List Op := [
  .pay ⟨13,[0,0,0,0,0,0,1,3,4,4,3,3,3,3,4,6],3,10,[]⟩
]
noncomputable def out0 : List Frame := []
theorem check0 : run base page0 [initial] = some out0 := by decide +kernel

noncomputable def pages : List (List Op) := [page0]
theorem certified : Certified base pages :=
  ⟨by decide +kernel, .more check0 (.nil)⟩
end Heavy.AllLow.R_699
namespace Heavy.AllLow.R_700
set_option maxHeartbeats 6000000
set_option maxRecDepth 16384
noncomputable def base : List Nat := [9600,19200,33120,45568,52224,61440]

noncomputable def page0 : List Op := [
  .pay ⟨62,[0,0,0,0,0,7,7,7,24,17,7,17,17,24,17,24],14,48,[]⟩
]
noncomputable def out0 : List Frame := []
theorem check0 : run base page0 [initial] = some out0 := by decide +kernel

noncomputable def pages : List (List Op) := [page0]
theorem certified : Certified base pages :=
  ⟨by decide +kernel, .more check0 (.nil)⟩
end Heavy.AllLow.R_700
namespace Heavy.AllLow.R_701
set_option maxHeartbeats 6000000
set_option maxRecDepth 16384
noncomputable def base : List Nat := [9600,21760,33888,36352,59392,61440]

noncomputable def page0 : List Op := [
  .pay ⟨104,[0,0,0,0,0,7,7,31,31,7,45,7,31,31,31,45],28,76,[]⟩
]
noncomputable def out0 : List Frame := []
theorem check0 : run base page0 [initial] = some out0 := by decide +kernel

noncomputable def pages : List (List Op) := [page0]
theorem certified : Certified base pages :=
  ⟨by decide +kernel, .more check0 (.nil)⟩
end Heavy.AllLow.R_701
namespace Heavy.AllLow.R_702
set_option maxHeartbeats 6000000
set_option maxRecDepth 16384
noncomputable def base : List Nat := [9600,32920,33120,50688,59392,61440]

noncomputable def page0 : List Op := [
  .enter 16548,
  .bundle [16578,16770,16772,16580] 16578 ⟨50,[3,6,6,8,8,9,9,14,12,12,12,6,6,12,18,20],3,41,[]⟩,
  .image [1,0,2,3,4,5,6,7,8,9,10,11,12,13,14,15] [16578,16770],
  .bundle [16657,16658] 16657 ⟨680,[81,81,81,91,166,166,91,172,172,156,168,81,81,168,237,251],18,581,[]⟩,
  .image [0,1,2,4,3,5,6,7,8,9,10,11,12,13,14,15] [16657,16658],
  .enter 32899,
  .pay ⟨175,[20,20,20,23,23,43,23,63,43,40,40,20,20,40,60,66],9,146,[]⟩,
  .enter 33797,
  .pay ⟨34,[5,4,5,7,7,7,7,7,7,5,10,5,5,10,11,13],0,29,[]⟩,
  .image [1,0,2,3,4,5,6,7,8,9,10,11,12,13,14,15] [33797],
  .enter 33029,
  .pay ⟨261,[40,29,40,46,46,46,46,66,66,49,49,40,40,80,80,103],0,232,[33826]⟩,
  .image [1,0,2,3,4,5,6,7,8,9,10,11,12,13,14,15] [33029],
  .bundle [40965,40966] 40965 ⟨176,[24,24,24,33,33,33,33,41,41,27,35,24,27,59,54,69],0,152,[]⟩,
  .bundle [8752,8744] 8752 ⟨157,[0,0,0,25,25,25,25,36,36,21,32,0,42,53,63,71],33,124,[]⟩,
  .enter 32901,
  .pay ⟨556,[86,43,86,86,86,106,106,172,132,126,126,63,63,126,183,212],26,487,[]⟩,
  .image [1,0,2,3,4,5,6,7,8,9,10,11,12,13,14,15] [32901],
  .enter 16652,
  .pay ⟨2333,[0,0,267,440,332,474,315,596,579,318,579,159,159,579,900,965],522,1970,[]⟩,
  .image [0,1,2,4,3,5,6,7,8,9,10,11,12,13,14,15] [16652],
  .enter 8896,
  .pay ⟨246,[20,20,31,42,42,51,51,73,51,51,51,31,31,73,73,93],9,217,[]⟩,
  .enter 9264,
  .pay ⟨659,[0,0,75,102,108,155,80,177,152,90,165,45,45,165,252,272],147,557,[]⟩,
  .image [0,1,2,4,3,5,6,7,8,9,10,11,12,13,14,15] [9264],
  .bundle [16545,16546] 16545 ⟨274,[30,30,30,43,43,69,39,85,63,51,63,39,42,63,90,103],18,235,[]⟩,
  .pay ⟨153,[0,0,0,21,21,21,21,35,35,21,35,17,17,48,55,76],42,128,[8864]⟩,
  .image [0,1,2,3,4,6,5,7,8,9,10,11,12,13,14,15] [16548],
  .image [0,2,1,3,4,5,6,7,8,9,10,11,12,13,14,15] [16548,16580],
  .image [0,1,2,5,6,3,4,8,7,9,10,11,12,13,14,15] [16546,16548,16578,16580],
  .image [1,0,2,3,4,5,6,7,8,9,10,11,12,13,14,15] [16546,16578,16650,16658],
  .bundle [8744,8752,8776,8784] 8744 ⟨157,[0,0,0,25,25,25,25,36,36,21,32,0,42,53,63,71],33,124,[]⟩,
  .bundle [32899,33027] 32899 ⟨30,[4,4,3,5,5,5,5,9,9,8,8,4,4,8,9,11],0,26,[]⟩,
  .image [0,2,1,3,4,5,6,7,8,9,10,11,12,13,14,15] [32899,33027],
  .image [1,0,2,3,4,5,6,7,8,9,10,11,12,13,14,15] [32901,33029],
  .bundle [40963,40965,40966] 40963 ⟨171,[24,24,24,32,32,32,32,40,40,27,35,24,24,56,51,67],0,150,[]⟩,
  .pay ⟨155,[0,0,0,21,21,21,21,35,35,33,47,12,12,38,57,78],42,125,[]⟩
]
noncomputable def out0 : List Frame := []
theorem check0 : run base page0 [initial] = some out0 := by decide +kernel

noncomputable def pages : List (List Op) := [page0]
theorem certified : Certified base pages :=
  ⟨by decide +kernel, .more check0 (.nil)⟩
end Heavy.AllLow.R_702
namespace Heavy.AllLow.R_703
set_option maxHeartbeats 6000000
set_option maxRecDepth 16384
noncomputable def base : List Nat := [9600,35456,41056,49920,52224,61440]

noncomputable def page0 : List Op := [
  .pay ⟨98,[0,0,0,0,0,13,13,26,24,24,24,24,11,24,33,48],26,72,[]⟩
]
noncomputable def out0 : List Frame := []
theorem check0 : run base page0 [initial] = some out0 := by decide +kernel

noncomputable def pages : List (List Op) := [page0]
theorem certified : Certified base pages :=
  ⟨by decide +kernel, .more check0 (.nil)⟩
end Heavy.AllLow.R_703
namespace Heavy.AllLow.R_704
set_option maxHeartbeats 6000000
set_option maxRecDepth 16384
noncomputable def base : List Nat := [9744,14464,35584,41056,52224,61440]

noncomputable def page0 : List Op := [
  .pay ⟨74,[0,0,0,0,6,6,6,19,6,12,25,25,19,31,19,31],18,56,[]⟩
]
noncomputable def out0 : List Frame := []
theorem check0 : run base page0 [initial] = some out0 := by decide +kernel

noncomputable def pages : List (List Op) := [page0]
theorem certified : Certified base pages :=
  ⟨by decide +kernel, .more check0 (.nil)⟩
end Heavy.AllLow.R_704
namespace Heavy.AllLow.R_705
set_option maxHeartbeats 6000000
set_option maxRecDepth 16384
noncomputable def base : List Nat := [9744,33440,35584,41152,52224,61440]

noncomputable def page0 : List Op := [
  .enter 5504,
  .pay ⟨217,[0,0,0,0,34,27,27,54,27,61,61,54,27,61,54,108],48,169,[]⟩,
  .bundle [6288,10288,14368] 6288 ⟨4,[0,0,0,0,1,1,0,1,0,1,1,1,1,1,1,2],1,3,[]⟩,
  .image [0,1,2,3,4,6,5,7,12,13,10,14,8,9,11,15] [6288,10288,14368],
  .enter 21056,
  .pay ⟨14,[0,0,0,0,2,0,3,3,3,5,2,3,3,5,3,6],3,11,[]⟩,
  .image [0,1,2,3,4,6,5,7,12,13,10,14,8,9,11,15] [21056],
  .enter 5696,
  .pay ⟨5,[0,0,0,0,1,1,1,1,0,2,2,1,1,1,1,2],1,4,[]⟩,
  .image [0,1,2,3,4,6,5,7,12,13,10,14,8,9,11,15] [5696],
  .enter 16961,
  .pay ⟨116,[22,0,0,0,22,22,22,22,22,44,22,22,7,29,29,51],21,95,[]⟩,
  .image [1,0,2,3,4,5,6,7,8,9,10,11,12,13,14,15] [16961],
  .image [0,1,2,3,4,6,5,7,12,13,10,14,8,9,11,15] [16961,16962],
  .image [0,2,1,3,4,5,6,7,8,9,10,11,12,13,14,15] [10274,16962],
  .image [0,1,3,2,4,5,6,7,8,9,10,11,12,13,14,15] [10276,16964],
  .enter 32789,
  .bundle [32794,32818,32824,32850,32856] 32794 ⟨192,[26,26,26,26,52,31,31,36,26,57,52,52,26,57,52,68],0,172,[]⟩,
  .bundle [33290,40970] 33290 ⟨42,[5,5,5,5,10,5,5,10,5,15,10,10,5,15,10,15],2,35,[]⟩,
  .pay ⟨691,[102,0,102,0,151,57,57,114,78,184,172,201,78,184,201,336],147,565,[33802]⟩,
  .image [1,0,2,3,4,5,6,7,8,9,10,11,12,13,14,15] [32789],
  .image [0,1,3,2,4,5,6,7,8,9,10,11,12,13,14,15] [32789,32790],
  .image [0,2,1,3,4,5,6,7,8,9,10,11,12,13,14,15] [32789,32794],
  .enter 6720,
  .pay ⟨23,[0,0,0,0,2,1,5,5,4,7,3,5,5,11,5,10],6,17,[]⟩,
  .image [0,1,2,3,4,6,5,7,12,13,10,14,8,9,11,15] [6720],
  .bundle [36881,33041,37136] 36881 ⟨63,[9,0,0,0,12,5,5,10,9,17,17,14,9,17,14,33],18,50,[]⟩,
  .image [1,0,2,3,4,5,6,7,8,9,10,11,12,13,14,15] [33041,36881],
  .image [0,2,1,3,4,5,6,7,8,9,10,11,12,13,14,15] [33042,36882],
  .image [0,1,3,2,4,5,6,7,8,9,10,11,12,13,14,15] [33044,36884],
  .pay ⟨243,[0,0,0,0,29,37,37,74,8,74,66,45,8,74,45,127],87,193,[]⟩
]
noncomputable def out0 : List Frame := []
theorem check0 : run base page0 [initial] = some out0 := by decide +kernel

noncomputable def pages : List (List Op) := [page0]
theorem certified : Certified base pages :=
  ⟨by decide +kernel, .more check0 (.nil)⟩
end Heavy.AllLow.R_705
namespace Heavy.AllLow.R_706
set_option maxHeartbeats 6000000
set_option maxRecDepth 16384
noncomputable def base : List Nat := [9744,35456,41056,49920,52224,61440]

noncomputable def page0 : List Op := [
  .pay ⟨122,[0,0,0,0,26,11,11,7,26,33,26,26,19,37,45,63],33,89,[]⟩
]
noncomputable def out0 : List Frame := []
theorem check0 : run base page0 [initial] = some out0 := by decide +kernel

noncomputable def pages : List (List Op) := [page0]
theorem certified : Certified base pages :=
  ⟨by decide +kernel, .more check0 (.nil)⟩
end Heavy.AllLow.R_706
namespace Heavy.AllLow.R_707
set_option maxHeartbeats 6000000
set_option maxRecDepth 16384
noncomputable def base : List Nat := [9760,10264,35584,41152,52224,61440]

noncomputable def page0 : List Op := [
  .enter 9476,
  .pay ⟨264,[0,0,38,38,38,38,35,35,39,39,76,77,35,111,73,109],41,223,[10243,40963]⟩,
  .image [0,2,1,3,4,5,6,7,8,9,10,11,12,13,14,15] [9476],
  .image [1,0,2,3,4,5,6,7,8,9,10,11,12,13,14,15] [9474],
  .enter 10245,
  .pay ⟨25,[4,3,4,4,4,6,4,4,3,6,6,8,4,9,7,8],0,22,[]⟩,
  .image [1,0,2,3,4,5,6,7,8,9,10,11,12,13,14,15] [10245],
  .image [0,2,1,3,4,5,6,7,8,9,10,11,12,13,14,15] [10245],
  .enter 6304,
  .pay ⟨503,[0,0,0,156,156,89,44,67,37,103,89,193,89,222,89,170],88,415,[]⟩,
  .image [0,1,2,3,4,5,7,6,8,9,10,11,12,13,14,15] [6304],
  .enter 16968,
  .pay ⟨542,[0,0,0,126,75,92,99,48,51,143,92,126,123,215,174,222],102,440,[]⟩,
  .image [0,1,2,4,3,5,6,7,8,9,10,11,12,13,14,15] [16968],
  .image [0,1,2,3,4,5,7,6,8,9,10,11,12,13,14,15] [16968,16976],
  .enter 32810,
  .enter 32820,
  .pay ⟨30,[3,4,4,5,5,8,5,5,4,8,8,10,4,10,8,10],0,26,[]⟩,
  .image [2,1,0,3,4,5,6,7,8,9,10,11,12,13,14,15] [32820],
  .enter 33300,
  .pay ⟨1109,[108,144,162,216,198,288,186,186,144,306,293,329,144,366,293,371],0,983,[33809]⟩,
  .image [2,1,0,3,4,5,6,7,8,9,10,11,12,13,14,15] [33300],
  .pay ⟨495,[0,31,0,91,60,91,40,40,31,91,122,153,91,191,153,224],120,406,[]⟩,
  .image [0,1,2,4,3,5,6,7,8,9,10,11,12,13,14,15] [32810],
  .image [1,0,2,3,4,5,6,7,8,9,10,11,12,13,14,15] [32810,32818],
  .image [0,2,1,3,4,5,6,7,8,9,10,11,12,13,14,15] [32810,32818],
  .pay ⟨162,[0,0,0,22,22,22,13,13,13,35,35,48,35,70,48,74],44,131,[]⟩
]
noncomputable def out0 : List Frame := []
theorem check0 : run base page0 [initial] = some out0 := by decide +kernel

noncomputable def pages : List (List Op) := [page0]
theorem certified : Certified base pages :=
  ⟨by decide +kernel, .more check0 (.nil)⟩
end Heavy.AllLow.R_707
namespace Heavy.AllLow.R_708
set_option maxHeartbeats 6000000
set_option maxRecDepth 16384
noncomputable def base : List Nat := [9760,10432,14592,51712,52224,61440]

noncomputable def page0 : List Op := [
  .pay ⟨37,[0,0,0,0,0,7,4,4,7,7,7,11,11,18,11,11],8,29,[]⟩
]
noncomputable def out0 : List Frame := []
theorem check0 : run base page0 [initial] = some out0 := by decide +kernel

noncomputable def pages : List (List Op) := [page0]
theorem certified : Certified base pages :=
  ⟨by decide +kernel, .more check0 (.nil)⟩
end Heavy.AllLow.R_708
namespace Heavy.AllLow.R_709
set_option maxHeartbeats 6000000
set_option maxRecDepth 16384
noncomputable def base : List Nat := [9760,10560,41344,51712,52224,61440]

noncomputable def page0 : List Op := [
  .pay ⟨187,[0,0,0,0,0,38,29,6,35,38,38,67,29,73,67,73],47,140,[]⟩
]
noncomputable def out0 : List Frame := []
theorem check0 : run base page0 [initial] = some out0 := by decide +kernel

noncomputable def pages : List (List Op) := [page0]
theorem certified : Certified base pages :=
  ⟨by decide +kernel, .more check0 (.nil)⟩
end Heavy.AllLow.R_709
namespace Heavy.AllLow.R_710
set_option maxHeartbeats 6000000
set_option maxRecDepth 16384
noncomputable def base : List Nat := [9760,14464,19712,36352,41280,61440]

noncomputable def page0 : List Op := [
  .pay ⟨72,[0,0,0,0,0,1,16,2,17,18,19,19,18,34,17,33],19,53,[]⟩
]
noncomputable def out0 : List Frame := []
theorem check0 : run base page0 [initial] = some out0 := by decide +kernel

noncomputable def pages : List (List Op) := [page0]
theorem certified : Certified base pages :=
  ⟨by decide +kernel, .more check0 (.nil)⟩
end Heavy.AllLow.R_710
namespace Heavy.AllLow.R_711
set_option maxHeartbeats 6000000
set_option maxRecDepth 16384
noncomputable def base : List Nat := [9760,16800,35584,41152,52224,61440]

noncomputable def page0 : List Op := [
  .pay ⟨39,[0,0,0,0,0,10,10,10,10,10,10,10,0,10,10,20],9,30,[]⟩
]
noncomputable def out0 : List Frame := []
theorem check0 : run base page0 [initial] = some out0 := by decide +kernel

noncomputable def pages : List (List Op) := [page0]
theorem certified : Certified base pages :=
  ⟨by decide +kernel, .more check0 (.nil)⟩
end Heavy.AllLow.R_711
namespace Heavy.AllLow.R_712
set_option maxHeartbeats 6000000
set_option maxRecDepth 16384
noncomputable def base : List Nat := [9760,17040,35584,41152,52224,61440]

noncomputable def page0 : List Op := [
  .pay ⟨111,[0,0,0,0,30,17,13,30,30,47,17,30,13,30,30,43],21,90,[]⟩
]
noncomputable def out0 : List Frame := []
theorem check0 : run base page0 [initial] = some out0 := by decide +kernel

noncomputable def pages : List (List Op) := [page0]
theorem certified : Certified base pages :=
  ⟨by decide +kernel, .more check0 (.nil)⟩
end Heavy.AllLow.R_712
namespace Heavy.AllLow.R_713
set_option maxHeartbeats 6000000
set_option maxRecDepth 16384
noncomputable def base : List Nat := [9760,24768,35456,49920,52224,61440]

noncomputable def page0 : List Op := [
  .pay ⟨212,[0,0,0,0,0,38,27,33,60,71,38,33,27,65,87,93],54,158,[]⟩
]
noncomputable def out0 : List Frame := []
theorem check0 : run base page0 [initial] = some out0 := by decide +kernel

noncomputable def pages : List (List Op) := [page0]
theorem certified : Certified base pages :=
  ⟨by decide +kernel, .more check0 (.nil)⟩
end Heavy.AllLow.R_713
namespace Heavy.AllLow.R_714
set_option maxHeartbeats 6000000
set_option maxRecDepth 16384
noncomputable def base : List Nat := [9760,32824,35584,41152,52224,61440]

noncomputable def page0 : List Op := [
  .enter 33286,
  .pay ⟨181,[21,24,24,31,31,52,30,30,24,48,48,51,24,54,51,67],0,160,[]⟩,
  .image [1,0,2,3,4,5,6,7,8,9,10,11,12,13,14,15] [33286],
  .image [0,2,1,3,4,5,6,7,8,9,10,11,12,13,14,15] [33285],
  .enter 40966,
  .pay ⟨68,[3,9,9,11,11,20,9,9,9,18,18,18,9,24,18,26],3,56,[]⟩,
  .image [1,0,2,3,4,5,6,7,8,9,10,11,12,13,14,15] [40966],
  .image [0,2,1,3,4,5,6,7,8,9,10,11,12,13,14,15] [40965],
  .enter 32806,
  .pay ⟨1473,[177,189,189,248,248,437,244,244,201,378,390,414,201,445,414,540],0,1296,[]⟩,
  .image [1,0,2,3,4,5,6,7,8,9,10,11,12,13,14,15] [32806],
  .image [0,2,1,3,4,5,6,7,8,9,10,11,12,13,14,15] [32805],
  .enter 10250,
  .bundle [10260,10257] 10260 ⟨143,[18,18,18,27,27,37,24,24,18,37,37,45,19,43,37,52],0,125,[]⟩,
  .bundle [16968,17032] 16968 ⟨374,[0,39,0,78,39,86,39,39,54,101,62,108,78,125,93,171],63,311,[]⟩,
  .bundle [6240,10320,10384,6304] 6240 ⟨328,[0,28,0,100,72,100,39,39,33,61,61,94,39,106,72,144],56,272,[]⟩,
  .enter 9488,
  .pay ⟨126,[0,19,0,25,25,25,15,15,19,19,37,37,11,45,29,51],19,107,[]⟩,
  .enter 24848,
  .pay ⟨79,[0,6,0,21,15,16,9,9,15,16,16,21,6,31,21,30],12,67,[]⟩,
  .enter 10512,
  .pay ⟨55,[0,9,0,11,11,13,9,9,9,11,11,18,9,20,9,20],6,49,[]⟩,
  .enter 33538,
  .pay ⟨42,[0,6,0,10,4,9,4,4,6,11,9,10,5,15,9,19],8,34,[]⟩,
  .enter 33058,
  .pay ⟨284,[0,38,0,38,38,76,29,29,38,65,65,65,65,94,65,132],49,235,[]⟩,
  .bundle [33346,33410] 33346 ⟨363,[0,57,0,85,28,87,57,57,21,80,80,99,57,116,78,163],63,300,[]⟩,
  .enter 41217,
  .pay ⟨160,[18,18,0,36,18,37,18,18,33,34,34,48,18,55,33,69],21,139,[33798]⟩,
  .image [2,1,0,3,4,5,6,7,8,9,10,11,12,13,14,15] [41217],
  .enter 33289,
  .pay ⟨143,[12,18,0,36,18,28,18,18,12,34,35,43,18,46,31,61],24,125,[33798]⟩,
  .image [2,1,0,3,4,5,6,7,8,9,10,11,12,13,14,15] [33289],
  .bundle [33298,25104] 25104 ⟨438,[0,91,0,91,91,91,47,47,24,115,91,115,22,160,113,184],72,366,[]⟩,
  .pay ⟨90,[0,11,0,20,9,20,9,9,5,16,23,28,11,31,23,41],22,79,[33795,33798]⟩,
  .image [0,1,2,4,3,5,6,7,8,9,10,11,12,13,14,15] [10250],
  .image [1,0,2,3,4,5,6,7,8,9,10,11,12,13,14,15] [10250,10258],
  .image [0,2,1,3,4,5,6,7,8,9,10,11,12,13,14,15] [10250,10258],
  .enter 32932,
  .pay ⟨185,[0,0,15,23,23,50,18,33,33,45,45,66,15,45,48,89],36,149,[33795]⟩,
  .image [0,1,2,3,4,5,7,6,8,9,10,11,12,13,14,15] [32932],
  .image [0,2,1,3,4,5,6,7,8,9,10,11,12,13,14,15] [32868,32932],
  .image [1,0,2,3,4,5,6,7,8,9,10,11,12,13,14,15] [32866,32930],
  .enter 33858,
  .enter 16736,
  .pay ⟨84,[0,6,0,11,11,29,24,18,18,18,18,12,6,24,18,36],13,71,[]⟩,
  .bundle [36897,33057] 36897 ⟨141,[19,10,0,19,19,38,29,19,28,28,37,36,19,38,27,65],19,112,[]⟩,
  .enter 33412,
  .pay ⟨2261,[0,207,225,381,381,491,432,450,243,578,614,540,243,578,540,1008],330,1829,[]⟩,
  .image [2,1,0,3,4,5,6,7,8,9,10,11,12,13,14,15] [33412],
  .enter 16976,
  .pay ⟨64,[0,7,0,7,14,15,14,7,11,19,15,18,7,15,14,28],10,54,[]⟩,
  .image [0,1,2,4,3,5,6,7,8,9,10,11,12,13,14,15] [16976],
  .pay ⟨818,[0,63,0,120,120,179,126,63,120,179,230,228,108,230,216,399],177,686,[6240,33797]⟩
]
noncomputable def out0 : List Frame := [⟨[],[],[32865,32929,32866,32930,32868,32932,10252,10260,10249,10257,10258,10250,32803,32805,32806,40963,40965,40966,33283,33285,33286],[33858]⟩]
theorem check0 : run base page0 [initial] = some out0 := by decide +kernel

noncomputable def page1 : List Op := [
  .image [0,1,2,3,4,5,7,6,8,9,10,11,12,13,14,15] [33858],
  .image [1,0,2,3,4,5,6,7,8,9,10,11,12,13,14,15] [33858,33922],
  .image [0,2,1,3,4,5,6,7,8,9,10,11,12,13,14,15] [33858,33922],
  .bundle [16800,16736] 16800 ⟨56,[0,0,0,11,11,22,11,11,11,11,11,11,3,14,14,25],9,47,[]⟩,
  .enter 17040,
  .pay ⟨1295,[0,0,0,155,281,281,127,253,339,465,212,425,84,337,296,578],252,1071,[6304,16968]⟩,
  .image [0,1,2,4,3,5,6,7,8,9,10,11,12,13,14,15] [17040],
  .image [0,1,2,3,4,5,7,6,8,9,10,11,12,13,14,15] [17032,17040],
  .enter 33798,
  .enter 33409,
  .pay ⟨49,[6,6,6,12,12,12,6,12,6,12,13,13,6,12,13,19],0,43,[]⟩,
  .image [0,1,2,3,4,5,7,6,8,9,10,11,12,13,14,15] [33409],
  .pay ⟨1874,[0,216,216,321,321,392,216,216,318,389,491,522,315,602,519,840],213,1547,[37377]⟩,
  .image [1,0,2,3,4,5,6,7,8,9,10,11,12,13,14,15] [33798],
  .image [0,2,1,3,4,5,6,7,8,9,10,11,12,13,14,15] [33797],
  .enter 6240,
  .enter 10276,
  .pay ⟨8,[0,0,2,1,1,3,1,1,1,1,1,3,1,3,2,3],1,7,[]⟩,
  .image [0,2,1,3,4,5,6,7,8,9,10,11,12,13,14,15] [10276],
  .image [1,0,2,3,4,5,6,7,8,9,10,11,12,13,14,15] [10274],
  .enter 33346,
  .pay ⟨252,[0,45,0,38,38,83,60,15,15,60,53,64,45,64,53,113],41,211,[]⟩,
  .image [1,0,2,3,4,5,6,7,8,9,10,11,12,13,14,15] [33346],
  .image [0,2,1,3,4,5,6,7,8,9,10,11,12,13,14,15] [33346],
  .enter 6304,
  .pay ⟨267,[0,0,0,30,30,87,53,53,34,38,38,74,53,104,34,121],59,212,[]⟩,
  .pay ⟨296,[0,0,0,59,59,82,27,27,32,55,55,64,54,104,86,145],69,254,[16992,17056]⟩,
  .image [0,1,2,3,4,5,7,6,8,9,10,11,12,13,14,15] [6240],
  .enter 17056,
  .pay ⟨32,[0,0,0,3,3,11,4,8,7,11,4,7,4,8,8,15],6,26,[]⟩,
  .image [0,1,2,3,4,5,7,6,8,9,10,11,12,13,14,15] [17056],
  .enter 10274,
  .pay ⟨393,[0,71,0,47,47,118,39,39,71,71,71,142,24,134,95,181],70,323,[]⟩,
  .image [1,0,2,3,4,5,6,7,8,9,10,11,12,13,14,15] [10274],
  .image [0,2,1,3,4,5,6,7,8,9,10,11,12,13,14,15] [10274],
  .pay ⟨245,[0,0,0,33,33,55,29,29,33,55,55,66,29,80,62,124],66,208,[9480,9488]⟩
]
noncomputable def out1 : List Frame := []
theorem check1 : run base page1 out0 = some out1 := by decide +kernel

noncomputable def pages : List (List Op) := [page0,page1]
theorem certified : Certified base pages :=
  ⟨by decide +kernel, .more check0 (.more check1 (.nil))⟩
end Heavy.AllLow.R_714
namespace Heavy.AllLow.R_715
set_option maxHeartbeats 6000000
set_option maxRecDepth 16384
noncomputable def base : List Nat := [9792,10288,41344,51712,52224,61440]

noncomputable def page0 : List Op := [
  .pay ⟨172,[0,0,0,0,21,21,37,14,14,37,37,58,21,72,58,72],42,130,[]⟩
]
noncomputable def out0 : List Frame := []
theorem check0 : run base page0 [initial] = some out0 := by decide +kernel

noncomputable def pages : List (List Op) := [page0]
theorem certified : Certified base pages :=
  ⟨by decide +kernel, .more check0 (.nil)⟩
end Heavy.AllLow.R_715
namespace Heavy.AllLow.R_716
set_option maxHeartbeats 6000000
set_option maxRecDepth 16384
noncomputable def base : List Nat := [9792,16736,41344,51712,52224,61440]

noncomputable def page0 : List Op := [
  .pay ⟨81,[0,0,0,0,0,7,30,7,14,23,23,23,0,30,30,30],21,60,[]⟩
]
noncomputable def out0 : List Frame := []
theorem check0 : run base page0 [initial] = some out0 := by decide +kernel

noncomputable def pages : List (List Op) := [page0]
theorem certified : Certified base pages :=
  ⟨by decide +kernel, .more check0 (.nil)⟩
end Heavy.AllLow.R_716
namespace Heavy.AllLow.R_717
set_option maxHeartbeats 6000000
set_option maxRecDepth 16384
noncomputable def base : List Nat := [9792,16832,41344,51712,52224,61440]

noncomputable def page0 : List Op := [
  .pay ⟨65,[0,0,0,0,0,0,17,12,12,12,12,12,12,24,24,31],17,48,[]⟩
]
noncomputable def out0 : List Frame := []
theorem check0 : run base page0 [initial] = some out0 := by decide +kernel

noncomputable def pages : List (List Op) := [page0]
theorem certified : Certified base pages :=
  ⟨by decide +kernel, .more check0 (.nil)⟩
end Heavy.AllLow.R_717
namespace Heavy.AllLow.R_718
set_option maxHeartbeats 6000000
set_option maxRecDepth 16384
noncomputable def base : List Nat := [9792,17280,21760,36352,59392,61440]

noncomputable def page0 : List Op := [
  .pay ⟨85,[0,0,0,0,0,0,25,7,14,32,32,25,7,25,32,25],21,64,[]⟩
]
noncomputable def out0 : List Frame := []
theorem check0 : run base page0 [initial] = some out0 := by decide +kernel

noncomputable def pages : List (List Op) := [page0]
theorem certified : Certified base pages :=
  ⟨by decide +kernel, .more check0 (.nil)⟩
end Heavy.AllLow.R_718
namespace Heavy.AllLow.R_719
set_option maxHeartbeats 6000000
set_option maxRecDepth 16384
noncomputable def base : List Nat := [9792,19712,26752,36352,41248,61440]

noncomputable def page0 : List Op := [
  .pay ⟨109,[0,0,0,0,0,15,19,19,15,34,34,34,15,49,34,30],26,83,[]⟩
]
noncomputable def out0 : List Frame := []
theorem check0 : run base page0 [initial] = some out0 := by decide +kernel

noncomputable def pages : List (List Op) := [page0]
theorem certified : Certified base pages :=
  ⟨by decide +kernel, .more check0 (.nil)⟩
end Heavy.AllLow.R_719
namespace Heavy.AllLow.R_720
set_option maxHeartbeats 6000000
set_option maxRecDepth 16384
noncomputable def base : List Nat := [9792,19712,26752,36352,49248,61440]

noncomputable def page0 : List Op := [
  .pay ⟨104,[0,0,0,0,0,2,25,23,1,25,26,26,25,48,51,27],28,76,[]⟩
]
noncomputable def out0 : List Frame := []
theorem check0 : run base page0 [initial] = some out0 := by decide +kernel

noncomputable def pages : List (List Op) := [page0]
theorem certified : Certified base pages :=
  ⟨by decide +kernel, .more check0 (.nil)⟩
end Heavy.AllLow.R_720
namespace Heavy.AllLow.R_721
set_option maxHeartbeats 6000000
set_option maxRecDepth 16384
noncomputable def base : List Nat := [9792,24736,35008,49920,52224,61440]

noncomputable def page0 : List Op := [
  .pay ⟨19,[0,0,0,0,0,2,5,2,4,4,4,4,4,6,9,8],5,14,[]⟩
]
noncomputable def out0 : List Frame := []
theorem check0 : run base page0 [initial] = some out0 := by decide +kernel

noncomputable def pages : List (List Op) := [page0]
theorem certified : Certified base pages :=
  ⟨by decide +kernel, .more check0 (.nil)⟩
end Heavy.AllLow.R_721
namespace Heavy.AllLow.R_722
set_option maxHeartbeats 6000000
set_option maxRecDepth 16384
noncomputable def base : List Nat := [9792,32880,41344,51712,52224,61440]

noncomputable def page0 : List Op := [
  .pay ⟨81,[0,0,0,0,7,7,30,7,7,23,23,23,0,30,23,37],21,60,[]⟩
]
noncomputable def out0 : List Frame := []
theorem check0 : run base page0 [initial] = some out0 := by decide +kernel

noncomputable def pages : List (List Op) := [page0]
theorem certified : Certified base pages :=
  ⟨by decide +kernel, .more check0 (.nil)⟩
end Heavy.AllLow.R_722
namespace Heavy.AllLow.R_723
set_option maxHeartbeats 6000000
set_option maxRecDepth 16384
noncomputable def base : List Nat := [9792,33120,41344,51712,52224,61440]

noncomputable def page0 : List Op := [
  .pay ⟨104,[0,0,0,0,0,7,38,7,14,31,31,31,0,38,31,45],28,76,[]⟩
]
noncomputable def out0 : List Frame := []
theorem check0 : run base page0 [initial] = some out0 := by decide +kernel

noncomputable def pages : List (List Op) := [page0]
theorem certified : Certified base pages :=
  ⟨by decide +kernel, .more check0 (.nil)⟩
end Heavy.AllLow.R_723
namespace Heavy.AllLow.R_724
set_option maxHeartbeats 6000000
set_option maxRecDepth 16384
noncomputable def base : List Nat := [9856,11008,24672,34112,52224,61440]

noncomputable def page0 : List Op := [
  .pay ⟨36,[0,0,0,0,0,5,6,11,6,11,12,6,5,16,11,12],8,28,[]⟩
]
noncomputable def out0 : List Frame := []
theorem check0 : run base page0 [initial] = some out0 := by decide +kernel

noncomputable def pages : List (List Op) := [page0]
theorem certified : Certified base pages :=
  ⟨by decide +kernel, .more check0 (.nil)⟩
end Heavy.AllLow.R_724
namespace Heavy.AllLow.R_725
set_option maxHeartbeats 6000000
set_option maxRecDepth 16384
noncomputable def base : List Nat := [9856,11008,34112,41008,52224,61440]

noncomputable def page0 : List Op := [
  .pay ⟨249,[0,0,0,0,21,21,51,55,55,59,106,55,4,80,55,127],63,186,[]⟩
]
noncomputable def out0 : List Frame := []
theorem check0 : run base page0 [initial] = some out0 := by decide +kernel

noncomputable def pages : List (List Op) := [page0]
theorem certified : Certified base pages :=
  ⟨by decide +kernel, .more check0 (.nil)⟩
end Heavy.AllLow.R_725
namespace Heavy.AllLow.R_726
set_option maxHeartbeats 6000000
set_option maxRecDepth 16384
noncomputable def base : List Nat := [9856,14592,19712,21056,36352,61440]

noncomputable def page0 : List Op := [
  .pay ⟨58,[0,0,0,0,0,0,7,7,15,14,22,22,22,15,15,15],14,44,[]⟩
]
noncomputable def out0 : List Frame := []
theorem check0 : run base page0 [initial] = some out0 := by decide +kernel

noncomputable def pages : List (List Op) := [page0]
theorem certified : Certified base pages :=
  ⟨by decide +kernel, .more check0 (.nil)⟩
end Heavy.AllLow.R_726
namespace Heavy.AllLow.R_727
set_option maxHeartbeats 6000000
set_option maxRecDepth 16384
noncomputable def base : List Nat := [9856,14592,33216,51712,52224,61440]

noncomputable def page0 : List Op := [
  .pay ⟨221,[0,0,0,0,0,0,26,50,65,39,39,54,69,93,69,80],48,173,[]⟩
]
noncomputable def out0 : List Frame := []
theorem check0 : run base page0 [initial] = some out0 := by decide +kernel

noncomputable def pages : List (List Op) := [page0]
theorem certified : Certified base pages :=
  ⟨by decide +kernel, .more check0 (.nil)⟩
end Heavy.AllLow.R_727
namespace Heavy.AllLow.R_728
set_option maxHeartbeats 6000000
set_option maxRecDepth 16384
noncomputable def base : List Nat := [9856,16992,21760,36352,59392,61440]

noncomputable def page0 : List Op := [
  .pay ⟨62,[0,0,0,0,0,7,7,17,7,24,24,17,7,17,24,17],14,48,[]⟩
]
noncomputable def out0 : List Frame := []
theorem check0 : run base page0 [initial] = some out0 := by decide +kernel

noncomputable def pages : List (List Op) := [page0]
theorem certified : Certified base pages :=
  ⟨by decide +kernel, .more check0 (.nil)⟩
end Heavy.AllLow.R_728
