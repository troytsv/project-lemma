module

public import Lemma040.Route

@[expose] public section

namespace Heavy.AllLow.R_178
set_option maxHeartbeats 6000000
set_option maxRecDepth 16384
noncomputable def base : List Nat := [5888,11008,16944,33472,52224,61440]

noncomputable def page0 : List Op := [
  .enter 33292,
  .bundle [16899,33283] 16899 ⟨28,[4,4,4,4,4,4,4,4,6,10,5,5,7,7,10,10],0,24,[]⟩,
  .bundle [16901,16902] 16901 ⟨130,[14,14,30,16,24,24,22,22,40,48,27,27,27,27,38,38],0,116,[]⟩,
  .image [0,1,3,2,4,5,6,7,8,9,10,11,12,13,14,15] [16901,16902],
  .bundle [16961,16962] 16961 ⟨304,[32,32,44,44,54,54,76,44,98,110,65,65,65,65,86,88],0,272,[]⟩,
  .image [0,1,2,3,4,5,7,6,8,9,10,11,12,13,14,15] [16961,16962],
  .bundle [33058,33057,16930,16929] 33058 ⟨348,[38,38,54,54,54,92,56,56,108,126,73,73,73,73,92,110],0,310,[]⟩,
  .image [0,1,2,3,5,4,6,7,8,9,10,11,12,13,14,15] [16929,16930,33057,33058],
  .bundle [16708,16712,16772,16776] 16708 ⟨102,[0,0,14,14,28,28,14,14,28,42,17,17,17,17,34,34],12,90,[]⟩,
  .pay ⟨730,[0,0,84,84,112,112,84,84,240,324,155,155,155,155,182,238],140,634,[]⟩,
  .image [0,2,1,3,4,5,6,7,8,9,10,11,12,13,14,15] [33292],
  .image [0,1,2,3,6,7,4,5,8,9,10,11,12,13,15,14] [33290,33292],
  .image [1,0,2,3,4,5,6,7,8,9,10,11,12,13,14,15] [16906,33290],
  .image [0,1,3,2,4,5,6,7,8,9,10,11,12,13,14,15] [16905,16906,33289,33290],
  .image [0,2,1,3,4,5,6,7,8,9,10,11,12,13,14,15] [16901,33285],
  .enter 9376,
  .pay ⟨322,[0,0,0,0,52,76,52,76,116,116,85,73,73,85,82,82],48,274,[]⟩,
  .image [0,1,2,3,5,4,6,7,8,9,10,11,12,13,14,15] [9376],
  .image [0,1,2,3,4,5,7,6,8,9,10,11,12,13,14,15] [9360,9376],
  .image [0,1,2,3,4,5,6,7,8,9,12,13,10,11,14,15] [9296,9312,9360,9376],
  .enter 49416,
  .pay ⟨12,[0,0,0,4,1,1,1,1,4,5,2,2,2,2,5,5],2,10,[]⟩,
  .image [0,1,3,2,4,5,6,7,8,9,10,11,12,13,14,15] [49416],
  .image [0,2,1,3,4,5,6,7,8,9,10,11,12,13,14,15] [49412],
  .image [1,0,2,3,4,5,6,7,8,9,10,11,12,13,14,15] [49410],
  .enter 16772,
  .enter 33048,
  .bundle [16706,16708,33348] 16706 ⟨6,[0,1,1,1,2,1,1,1,2,2,1,1,1,1,2,2],0,5,[]⟩,
  .image [1,0,2,3,4,5,6,7,8,9,10,11,12,13,14,15] [16706],
  .bundle [33042,33041] 33042 ⟨142,[16,16,16,16,44,28,28,28,38,50,27,27,27,27,44,44],0,126,[]⟩,
  .bundle [16770,16769] 16770 ⟨142,[16,16,16,16,28,28,28,44,38,50,27,27,27,27,44,44],0,126,[]⟩,
  .bundle [33058,33064,16936] 33058 ⟨6,[0,1,1,1,1,1,1,2,2,2,1,1,1,1,2,2],0,5,[]⟩,
  .image [1,0,2,3,4,5,6,7,8,9,10,11,12,13,14,15] [33058],
  .bundle [33410,33409,33416,16776] 16776 ⟨34,[4,4,4,4,6,6,6,10,10,12,7,7,7,7,10,10],0,30,[]⟩,
  .bundle [16712,16736] 16712 ⟨54,[0,0,4,8,12,12,12,8,18,18,9,9,9,9,20,16],8,50,[]⟩,
  .enter 33060,
  .pay ⟨54,[0,0,8,4,8,12,12,12,18,18,9,9,9,9,16,20],8,50,[]⟩,
  .enter 17728,
  .pay ⟨2281,[0,0,38,201,717,516,373,373,679,851,404,366,385,385,827,684],402,1977,[]⟩,
  .image [0,1,2,3,4,5,6,7,8,9,12,13,10,11,14,15] [17728],
  .image [0,1,2,3,4,5,6,7,8,9,11,10,13,12,14,15] [17728,20800],
  .enter 33044,
  .pay ⟨906,[104,104,156,104,236,132,148,200,288,280,183,183,183,183,262,278],0,846,[]⟩,
  .bundle [17928,25096] 17928 ⟨106,[0,0,1,10,14,14,33,34,24,47,20,15,15,20,31,40],18,92,[]⟩,
  .image [0,1,2,3,4,5,6,7,8,9,12,13,10,11,14,15] [17928,25096],
  .bundle [34308,41476] 34308 ⟨412,[0,0,36,0,124,124,52,60,93,181,76,62,62,76,155,119],76,384,[]⟩,
  .image [0,1,2,3,4,5,6,7,8,9,12,13,10,11,14,15] [34308,41476],
  .enter 35104,
  .pay ⟨1221,[0,0,117,0,195,209,248,365,365,443,203,217,210,210,374,427],234,1182,[]⟩,
  .image [0,1,2,3,4,5,6,7,8,9,12,13,10,11,14,15] [35104],
  .image [0,1,2,3,4,5,6,7,8,9,11,10,13,12,14,15] [35104,41248],
  .pay ⟨194,[0,0,6,6,44,38,38,44,49,81,32,32,32,32,65,65],42,190,[]⟩,
  .image [0,1,2,3,5,4,6,7,8,9,10,11,12,13,14,15] [33048],
  .image [0,3,2,1,4,5,6,7,8,9,10,11,12,13,14,15] [33048,33064],
  .image [1,0,2,3,4,5,6,7,8,9,10,11,12,13,14,15] [33042,33058],
  .enter 6660,
  .pay ⟨8,[0,0,2,0,2,2,1,1,1,4,1,2,2,1,3,2],1,7,[]⟩
]
noncomputable def out0 : List Frame := [⟨[16772],[],[33041,33057,33042,33058,33064,33048,49409,49410,49412,49416,6224,6240,6288,6304,9296,9312,9360,9376,16899,33283,16901,16902,33285,33286,16905,33289,16906,16908,33290,33292],[6660]⟩,⟨[],[],[49409,49410,49412,49416,6224,6240,6288,6304,9296,9312,9360,9376,16899,33283,16901,16902,33285,33286,16905,33289,16906,16908,33290,33292],[16772]⟩]
theorem check0 : run base page0 [initial] = some out0 := by decide +kernel

noncomputable def page1 : List Op := [
  .image [0,1,2,3,4,5,6,7,8,9,12,13,10,11,14,15] [6660],
  .bundle [10756,5636] 10756 ⟨112,[0,0,21,0,24,24,7,28,21,49,21,21,21,21,45,28],18,94,[]⟩,
  .enter 16706,
  .pay ⟨154,[0,16,16,0,36,36,28,28,50,54,25,25,25,25,60,44],24,138,[]⟩,
  .image [1,0,2,3,4,5,6,7,8,9,10,11,12,13,14,15] [16706],
  .image [0,3,2,1,4,5,6,7,8,9,10,11,12,13,14,15] [16706],
  .enter 22592,
  .pay ⟨59,[0,0,2,0,13,13,13,11,13,24,11,13,13,11,26,11],9,50,[]⟩,
  .image [0,1,2,3,4,5,6,7,8,9,12,13,10,11,14,15] [22592],
  .enter 28736,
  .pay ⟨12,[0,0,0,0,2,2,3,3,2,5,2,2,3,3,5,3],2,10,[]⟩,
  .image [0,1,2,3,4,5,6,7,8,9,12,13,10,11,14,15] [28736],
  .bundle [16708,33348] 16708 ⟨34,[0,0,5,0,8,8,5,5,10,14,5,5,5,5,14,10],6,29,[]⟩,
  .bundle [16776,16769,16770,33416,33409,33410] 16776 ⟨34,[4,4,4,4,6,6,6,10,10,12,7,7,7,7,10,10],0,30,[]⟩,
  .enter 16962,
  .pay ⟨314,[0,48,48,0,44,44,68,68,82,126,53,53,53,53,116,92],48,286,[]⟩,
  .image [1,0,2,3,4,5,6,7,8,9,10,11,12,13,14,15] [16962],
  .image [0,3,2,1,4,5,6,7,8,9,10,11,12,13,14,15] [16962],
  .bundle [33060,33120] 33060 ⟨274,[0,0,40,0,44,80,44,48,88,92,47,47,47,47,90,90],52,262,[]⟩,
  .image [0,1,2,3,5,4,6,7,8,9,10,11,12,13,14,15] [33060,33120],
  .pay ⟨34,[0,0,3,0,7,7,4,7,9,13,6,6,6,6,13,10],8,32,[]⟩,
  .image [0,1,2,3,4,5,7,6,8,9,10,11,12,13,14,15] [16772],
  .image [0,2,1,3,4,5,6,7,8,9,10,11,12,13,14,15] [16708,16772],
  .image [0,1,2,3,6,7,4,5,8,9,10,11,12,13,15,14] [16706,16708,16770,16772],
  .image [1,0,2,3,4,5,6,7,8,9,10,11,12,13,14,15] [16706,16770,33042,33058],
  .image [0,1,3,2,4,5,6,7,8,9,10,11,12,13,14,15] [16708,16772,33044,33060],
  .pay ⟨68,[0,0,0,0,10,10,10,10,20,30,15,15,15,15,20,20],18,60,[]⟩
]
noncomputable def out1 : List Frame := []
theorem check1 : run base page1 out0 = some out1 := by decide +kernel

noncomputable def pages : List (List Op) := [page0,page1]
theorem certified : Certified base pages :=
  ⟨by decide +kernel, .more check0 (.more check1 (.nil))⟩
end Heavy.AllLow.R_178
namespace Heavy.AllLow.R_179
set_option maxHeartbeats 6000000
set_option maxRecDepth 16384
noncomputable def base : List Nat := [5888,11008,17056,33472,52224,61440]

noncomputable def page0 : List Op := [
  .pay ⟨18,[0,0,0,0,0,4,4,8,4,8,3,3,3,3,6,6],4,14,[]⟩
]
noncomputable def out0 : List Frame := []
theorem check0 : run base page0 [initial] = some out0 := by decide +kernel

noncomputable def pages : List (List Op) := [page0]
theorem certified : Certified base pages :=
  ⟨by decide +kernel, .more check0 (.nil)⟩
end Heavy.AllLow.R_179
namespace Heavy.AllLow.R_180
set_option maxHeartbeats 6000000
set_option maxRecDepth 16384
noncomputable def base : List Nat := [5888,11008,33328,33472,52224,61440]

noncomputable def page0 : List Op := [
  .enter 9376,
  .pay ⟨24,[0,0,0,0,4,6,4,6,5,9,6,5,5,6,5,9],4,20,[]⟩,
  .image [0,1,2,3,5,4,6,7,8,9,10,11,12,13,14,15] [9376],
  .image [0,1,2,3,4,5,7,6,8,9,10,11,12,13,14,15] [9360,9376],
  .image [0,1,2,3,4,5,6,7,8,9,12,13,10,11,14,15] [9296,9312,9360,9376],
  .enter 16800,
  .enter 16906,
  .enter 16901,
  .pay ⟨28,[4,4,4,4,4,4,4,4,6,10,5,5,7,7,10,10],0,24,[]⟩,
  .pay ⟨53,[0,9,0,9,9,9,9,9,13,22,9,9,9,9,14,23],8,45,[]⟩,
  .image [1,0,2,3,4,5,6,7,8,9,10,11,12,13,14,15] [16906],
  .image [0,1,3,2,4,5,6,7,8,9,10,11,12,13,14,15] [16905,16906],
  .image [0,1,2,3,4,5,6,7,14,15,10,12,11,13,8,9] [16901,16902,16905,16906],
  .image [0,2,1,3,4,5,6,7,8,9,10,11,12,13,14,15] [16901,16906,33029,33034],
  .bundle [49416,17160,33544] 49416 ⟨140,[0,0,0,50,8,8,8,8,50,62,23,23,23,23,50,62],28,116,[]⟩,
  .image [0,1,3,2,4,5,6,7,8,9,10,11,12,13,14,15] [17160,33544,49416],
  .image [0,2,1,3,4,5,6,7,8,9,10,11,12,13,14,15] [17156,33540,49412],
  .image [1,0,2,3,4,5,6,7,8,9,10,11,12,13,14,15] [17154,33538,49410],
  .enter 16968,
  .enter 16914,
  .pay ⟨18,[0,3,0,3,3,3,3,3,4,7,3,3,4,4,6,6],2,16,[]⟩,
  .image [1,0,2,3,4,5,6,7,8,9,10,11,12,13,14,15] [16914],
  .image [0,2,1,3,4,5,6,7,8,9,10,11,12,13,14,15] [16914],
  .enter 33048,
  .pay ⟨12,[0,0,0,2,2,2,2,2,3,5,2,2,2,2,3,5],2,10,[]⟩,
  .bundle [33092,33089,33090] 33092 ⟨76,[10,10,10,10,10,16,20,16,20,26,15,15,15,15,20,26],0,66,[]⟩,
  .enter 16784,
  .pay ⟨234,[0,0,0,28,40,40,28,40,62,102,35,35,35,35,76,88],56,206,[]⟩,
  .pay ⟨49,[0,0,0,12,3,8,15,8,11,22,8,8,8,8,17,16],10,46,[33104]⟩,
  .image [0,1,3,2,4,5,6,7,8,9,10,11,12,13,14,15] [16968],
  .image [0,1,2,3,6,7,4,5,8,9,10,11,12,13,14,15] [16964,16968],
  .image [0,1,2,3,4,5,6,7,14,15,10,12,11,13,8,9] [16916,16920,16964,16968],
  .image [0,2,1,3,4,5,6,7,8,9,10,11,12,13,14,15] [16916,16964,33044,33092],
  .image [1,0,2,3,4,5,6,7,8,9,10,11,12,13,14,15] [16914,16962,33042,33090],
  .enter 21000,
  .pay ⟨230,[0,0,0,84,29,29,29,29,55,113,30,56,84,26,85,59],32,198,[]⟩,
  .image [0,1,3,2,4,5,6,7,8,9,10,11,12,13,14,15] [21000],
  .image [0,1,2,3,4,5,6,7,8,9,12,13,10,11,14,15] [20996,21000],
  .image [0,1,2,3,4,5,6,7,8,9,11,10,13,12,14,15] [17924,17928,20996,21000],
  .image [0,1,2,3,4,5,6,7,14,15,10,12,11,13,8,9] [17924,17928,18948,18952,20996,21000,25092,25096],
  .image [0,2,1,3,4,5,6,7,8,9,10,11,12,13,14,15] [17924,18948,20996,25092,34052,35076,37124,41220],
  .image [1,0,2,3,4,5,6,7,8,9,10,11,12,13,14,15] [17922,18946,20994,25090,34050,35074,37122,41218],
  .enter 17032,
  .enter 16736,
  .pay ⟨47,[0,0,0,2,0,9,9,11,13,20,7,7,7,7,14,19],13,36,[]⟩,
  .enter 5664,
  .pay ⟨418,[0,0,0,21,31,109,7,106,78,194,109,73,109,73,125,111],99,319,[]⟩,
  .image [0,1,2,3,4,5,6,7,8,9,11,10,13,12,14,15] [5664],
  .enter 6688,
  .pay ⟨187,[0,0,0,36,1,55,10,46,27,92,28,55,55,28,65,39],30,157,[]⟩,
  .image [0,1,2,3,4,5,6,7,8,9,12,13,10,11,14,15] [6688],
  .enter 16929,
  .pay ⟨98,[12,0,0,12,12,24,12,24,26,38,17,17,17,17,32,32],16,82,[]⟩,
  .image [1,0,2,3,4,5,6,7,8,9,10,11,12,13,14,15] [16929],
  .image [0,2,1,3,4,5,6,7,8,9,10,11,12,13,14,15] [16930],
  .enter 33064,
  .pay ⟨240,[0,0,0,56,18,74,20,76,94,76,37,37,37,37,92,74],16,224,[]⟩,
  .enter 33313,
  .pay ⟨98,[8,0,0,20,8,16,8,28,24,40,17,17,17,17,30,34],20,86,[]⟩,
  .image [1,0,2,3,4,5,6,7,8,9,10,11,12,13,14,15] [33313],
  .image [0,2,1,3,4,5,6,7,8,9,10,11,12,13,14,15] [33314],
  .bundle [33153,33154,33156,16784] 16784 ⟨30,[4,4,4,4,5,5,5,9,8,10,6,6,6,6,8,10],0,26,[]⟩,
  .pay ⟨18,[0,0,0,4,2,2,2,6,4,8,3,3,3,3,6,6],4,18,[16720]⟩,
  .image [0,1,3,2,4,5,6,7,8,9,10,11,12,13,14,15] [17032],
  .image [0,1,2,3,6,7,4,5,8,9,10,11,12,13,14,15] [17028,17032]
]
noncomputable def out0 : List Frame := [⟨[16800],[],[17921,18945,20993,25089,34049,35073,37121,41217,17922,18946,20994,25090,34050,35074,37122,41218,34052,34056,37124,37128,35076,35080,41220,41224,18948,18952,25092,25096,17924,17928,20996,21000,16913,16961,33041,33089,16914,16962,33042,33090,33044,33048,33092,33096,16916,16920,16964,16968,17153,33537,49409,17154,33538,49410,17156,33540,49412,49416,17160,33544,16899,16908,33027,33036,33029,33030,33033,33034,16901,16902,16905,16906,6224,6240,6288,6304,9296,9312,9360,9376],[16932,16936,17028,17032]⟩,⟨[],[],[6224,6240,6288,6304,9296,9312,9360,9376],[16800]⟩]
theorem check0 : run base page0 [initial] = some out0 := by decide +kernel

noncomputable def page1 : List Op := [
  .image [0,1,2,3,4,5,6,7,14,15,10,12,11,13,8,9] [16932,16936,17028,17032],
  .image [0,2,1,3,4,5,6,7,8,9,10,11,12,13,14,15] [16932,17028,33060,33156],
  .image [1,0,2,3,4,5,6,7,8,9,10,11,12,13,14,15] [16930,17026,33058,33154],
  .bundle [16784,17040,17168,17280,33168,49424,49536,33552] 16784 ⟨36,[0,0,0,0,8,8,0,8,10,16,5,5,5,5,10,16],10,28,[]⟩,
  .image [0,1,2,3,6,7,4,5,8,9,10,11,12,13,14,15] [16784,17040,17168,17280,33168,33552,49424,49536],
  .enter 25104,
  .pay ⟨624,[0,0,0,0,192,96,68,96,99,263,132,70,130,192,225,197],136,556,[]⟩,
  .image [0,1,2,3,4,5,6,7,8,9,12,13,10,11,14,15] [25104],
  .image [0,1,2,3,6,7,4,5,8,9,10,11,12,13,14,15] [18960,25104],
  .image [0,1,2,3,4,5,6,7,8,9,11,10,13,12,14,15] [18960,19008,25104,25152],
  .image [0,1,2,3,4,5,6,7,14,15,10,12,11,13,8,9] [17936,17984,18960,19008,21008,21056,25104,25152],
  .enter 42112,
  .pay ⟨264,[0,0,0,0,21,21,8,86,55,76,86,47,47,86,39,146],63,222,[17088]⟩,
  .image [0,1,2,3,4,5,6,7,8,9,12,13,10,11,14,15] [42112],
  .image [0,1,2,3,6,7,4,5,8,9,10,11,12,13,14,15] [39040,42112],
  .image [0,1,2,3,4,5,6,7,14,15,10,12,11,13,8,9] [38944,39040,42016,42112],
  .enter 35968,
  .pay ⟨83,[0,0,0,0,2,17,8,23,22,24,23,23,14,14,15,40],21,72,[17088]⟩,
  .image [0,1,2,3,4,5,6,7,8,9,12,13,10,11,14,15] [35968],
  .image [0,1,2,3,6,7,4,5,8,9,10,11,12,13,14,15] [35968,45184],
  .image [0,1,2,3,4,5,6,7,14,15,10,12,11,13,8,9] [35872,35968,45088,45184],
  .enter 33104,
  .pay ⟨72,[0,0,0,0,20,10,20,10,23,23,13,13,13,13,13,33],16,66,[]⟩,
  .image [0,1,2,3,4,5,6,7,14,15,10,12,11,13,8,9] [33104],
  .enter 16944,
  .pay ⟨198,[0,0,0,0,60,60,20,20,30,94,37,37,37,37,60,64],44,174,[16720]⟩,
  .image [0,1,2,3,6,7,4,5,8,9,10,11,12,13,14,15] [16944],
  .image [0,1,2,3,4,5,6,7,14,15,10,12,11,13,8,9] [16944,17088],
  .bundle [33313,33314,33316,33320] 33313 ⟨22,[0,0,0,0,2,4,2,4,5,9,4,4,4,4,5,9],8,22,[]⟩,
  .enter 17056,
  .pay ⟨50,[0,0,0,0,4,20,4,20,12,20,9,9,9,9,22,10],8,50,[16720]⟩,
  .image [0,1,2,3,4,5,6,7,14,15,10,12,11,13,8,9] [17056],
  .enter 19072,
  .pay ⟨245,[0,0,0,0,37,37,21,78,47,105,38,78,55,38,86,66],54,228,[16720]⟩,
  .image [0,1,2,3,4,5,6,7,8,9,12,13,10,11,14,15] [19072],
  .image [0,1,2,3,6,7,4,5,8,9,10,11,12,13,14,15] [19072,25216],
  .image [0,1,2,3,4,5,6,7,8,9,11,10,13,12,14,15] [18976,25120],
  .image [0,1,2,3,4,5,6,7,14,15,10,12,11,13,8,9] [17952,18976,21024,25120],
  .enter 16720,
  .enter 6248,
  .enter 6289,
  .pay ⟨30,[4,0,0,4,5,5,5,5,7,9,6,8,8,6,9,11],4,30,[]⟩,
  .image [1,0,2,3,4,5,6,7,8,9,10,11,12,13,14,15] [6289],
  .image [0,2,1,3,4,5,6,7,8,9,10,11,12,13,14,15] [6290],
  .pay ⟨76,[8,8,8,16,10,16,20,18,19,25,16,16,16,16,19,25],0,76,[]⟩,
  .image [0,1,3,2,4,5,6,7,8,9,10,11,12,13,14,15] [6248],
  .image [0,1,2,3,4,5,6,7,8,9,12,13,10,11,14,15] [6244,6248],
  .image [0,1,2,3,6,7,4,5,8,9,10,11,12,13,14,15] [6244,6248,9316,9320],
  .image [0,2,1,3,4,5,6,7,8,9,10,11,12,13,14,15] [6244,6292,9316,9364],
  .image [1,0,2,3,4,5,6,7,8,9,10,11,12,13,14,15] [6242,6290,9314,9362],
  .pay ⟨22,[2,2,2,2,4,4,4,4,5,9,4,4,4,4,5,9],2,22,[]⟩,
  .pay ⟨22,[0,0,0,0,1,1,5,5,4,10,4,4,4,4,4,10],8,22,[]⟩,
  .image [0,1,2,3,5,4,6,7,8,9,10,11,12,13,14,15] [16800],
  .image [0,1,2,3,4,5,7,6,8,9,10,11,12,13,14,15] [16784,16800],
  .enter 16908,
  .bundle [16899,33283] 16899 ⟨78,[12,12,12,12,12,12,12,12,18,30,15,15,15,15,24,28],0,70,[]⟩,
  .bundle [16961,16962] 16961 ⟨348,[38,38,54,54,56,56,92,54,108,126,73,73,73,73,92,110],0,310,[]⟩,
  .image [0,1,2,3,4,5,7,6,8,9,10,11,12,13,14,15] [16961,16962],
  .image [0,1,2,3,6,7,4,5,8,9,10,11,12,13,14,15] [16961,16962,17025,17026],
  .bundle [16902,16901,33030,33029] 16902 ⟨19,[2,2,5,3,3,3,3,3,6,7,4,4,4,4,5,6],0,17,[]⟩,
  .image [0,1,3,2,4,5,6,7,8,9,10,11,12,13,14,15] [16901,16902,33029,33030],
  .pay ⟨9,[0,0,1,1,1,1,1,1,3,4,2,2,2,2,2,3],2,8,[]⟩,
  .image [0,2,1,3,4,5,6,7,8,9,10,11,12,13,14,15] [16908],
  .image [0,1,2,3,4,5,6,7,14,15,10,12,11,13,8,9] [16906,16908],
  .image [1,0,2,3,4,5,6,7,8,9,10,11,12,13,14,15] [16906,33034]
]
noncomputable def out1 : List Frame := [⟨[],[],[16720,16736,16784,16800,6224,6240,6288,6304,9296,9312,9360,9376],[16905,33033,33034,33036,16906,16908]⟩]
theorem check1 : run base page1 out0 = some out1 := by decide +kernel

noncomputable def page2 : List Op := [
  .image [0,1,3,2,4,5,6,7,8,9,10,11,12,13,14,15] [16905,16906,33033,33034],
  .image [0,2,1,3,4,5,6,7,8,9,10,11,12,13,14,15] [16901,33029],
  .enter 49416,
  .pay ⟨40,[0,0,0,14,2,2,2,2,14,18,7,7,7,7,14,18],8,32,[]⟩,
  .image [0,1,3,2,4,5,6,7,8,9,10,11,12,13,14,15] [49416],
  .image [0,2,1,3,4,5,6,7,8,9,10,11,12,13,14,15] [49412],
  .image [1,0,2,3,4,5,6,7,8,9,10,11,12,13,14,15] [49410],
  .enter 17032,
  .enter 17922,
  .pay ⟨261,[0,20,0,20,28,28,40,60,68,116,60,43,50,53,65,93],60,209,[]⟩,
  .image [0,1,2,3,4,5,6,7,8,9,12,13,10,11,14,15] [17922],
  .image [1,0,2,3,4,5,6,7,8,9,10,11,12,13,14,15] [17922,20994],
  .image [0,1,2,3,4,5,6,7,8,9,11,10,13,12,14,15] [17921,17922,20993,20994],
  .image [0,2,1,3,4,5,6,7,8,9,10,11,12,13,14,15] [17922,18946,20994,25090],
  .enter 16930,
  .pay ⟨170,[0,14,0,14,22,36,22,36,44,74,31,31,31,31,46,62],36,136,[]⟩,
  .image [0,1,2,3,5,4,6,7,8,9,10,11,12,13,14,15] [16930],
  .image [1,0,2,3,4,5,6,7,8,9,10,11,12,13,14,15] [16914,16930],
  .image [0,2,1,3,4,5,6,7,8,9,10,11,12,13,14,15] [16914,16930],
  .enter 16962,
  .pay ⟨110,[0,16,0,16,16,16,16,16,32,48,23,23,25,25,32,32],14,96,[33285]⟩,
  .image [1,0,2,3,4,5,6,7,8,9,10,11,12,13,14,15] [16962],
  .image [0,2,1,3,4,5,6,7,8,9,10,11,12,13,14,15] [16962],
  .enter 9730,
  .pay ⟨906,[0,272,0,68,72,72,68,136,136,480,275,139,139,275,210,282],148,758,[]⟩,
  .image [1,0,2,3,4,5,6,7,8,9,10,11,12,13,14,15] [9730],
  .image [0,1,2,3,4,5,6,7,8,9,12,13,10,11,14,15] [9729,9730],
  .bundle [33048,33096] 33048 ⟨52,[0,0,0,8,10,2,14,14,13,21,9,9,9,9,13,21],10,42,[]⟩,
  .image [0,1,2,3,5,4,6,7,8,9,10,11,12,13,14,15] [33048],
  .enter 41992,
  .pay ⟨63,[0,0,0,18,5,5,7,11,11,23,18,11,11,18,11,30],11,52,[]⟩,
  .image [0,1,2,3,4,5,6,7,8,9,12,13,10,11,14,15] [41992],
  .enter 33286,
  .pay ⟨17,[0,2,2,2,2,2,2,4,5,7,3,4,3,4,4,6],2,15,[5633]⟩,
  .image [1,0,2,3,4,5,6,7,8,9,10,11,12,13,14,15] [33286],
  .image [0,2,1,3,4,5,6,7,8,9,10,11,12,13,14,15] [33285],
  .bundle [35848,45064] 35848 ⟨62,[0,0,0,12,6,6,6,18,14,26,13,13,13,13,12,24],12,52,[]⟩,
  .enter 33154,
  .pay ⟨137,[18,18,18,18,24,24,18,36,41,47,29,30,29,30,36,42],0,125,[5634]⟩,
  .image [1,0,2,3,4,5,6,7,8,9,10,11,12,13,14,15] [33154],
  .image [0,2,1,3,4,5,6,7,8,9,10,11,12,13,14,15] [33154],
  .pay ⟨426,[0,0,0,44,44,44,36,80,116,196,89,89,89,89,106,142],124,374,[]⟩,
  .image [0,1,2,3,4,5,7,6,8,9,10,11,12,13,14,15] [17032],
  .image [0,1,3,2,4,5,6,7,8,9,10,11,12,13,14,15] [16968,17032],
  .image [0,1,2,3,6,7,4,5,8,9,10,11,12,13,14,15] [16964,16968,17028,17032],
  .image [0,1,2,3,4,5,6,7,14,15,10,12,11,13,8,9] [16916,16920,16932,16936,16964,16968,17028,17032],
  .image [0,2,1,3,4,5,6,7,8,9,10,11,12,13,14,15] [16916,16932,16964,17028,33044,33060,33092,33156],
  .image [1,0,2,3,4,5,6,7,8,9,10,11,12,13,14,15] [16914,16930,16962,17026,33042,33058,33090,33154],
  .bundle [17056,16944,16992,17040,17088,16976] 17056 ⟨88,[0,0,0,0,14,14,14,14,14,42,17,17,17,17,20,34],26,76,[]⟩,
  .image [0,1,2,3,4,5,6,7,14,15,10,12,11,13,8,9] [16944,16976,16992,17040,17056,17088],
  .enter 33290,
  .pay ⟨28,[0,3,0,3,3,3,3,3,6,12,6,6,6,6,6,12],7,24,[]⟩,
  .image [1,0,2,3,4,5,6,7,8,9,10,11,12,13,14,15] [33290],
  .image [0,1,3,2,4,5,6,7,8,9,10,11,12,13,14,15] [33289,33290],
  .image [0,2,1,3,4,5,6,7,8,9,10,11,12,13,14,15] [33285,33290],
  .pay ⟨34,[0,0,0,0,3,3,3,3,8,14,8,8,8,8,8,14],12,30,[]⟩
]
noncomputable def out2 : List Frame := []
theorem check2 : run base page2 out1 = some out2 := by decide +kernel

noncomputable def pages : List (List Op) := [page0,page1,page2]
theorem certified : Certified base pages :=
  ⟨by decide +kernel, .more check0 (.more check1 (.more check2 (.nil)))⟩
end Heavy.AllLow.R_180
namespace Heavy.AllLow.R_181
set_option maxHeartbeats 6000000
set_option maxRecDepth 16384
noncomputable def base : List Nat := [5888,16736,41344,51712,52224,61440]

noncomputable def page0 : List Op := [
  .pay ⟨60,[0,0,0,0,0,7,7,7,23,16,16,16,16,7,23,23],14,46,[]⟩
]
noncomputable def out0 : List Frame := []
theorem check0 : run base page0 [initial] = some out0 := by decide +kernel

noncomputable def pages : List (List Op) := [page0]
theorem certified : Certified base pages :=
  ⟨by decide +kernel, .more check0 (.nil)⟩
end Heavy.AllLow.R_181
namespace Heavy.AllLow.R_182
set_option maxHeartbeats 6000000
set_option maxRecDepth 16384
noncomputable def base : List Nat := [5888,16832,41344,51712,52224,61440]

noncomputable def page0 : List Op := [
  .pay ⟨83,[0,0,0,0,0,0,7,14,31,24,24,24,24,7,31,31],21,62,[]⟩
]
noncomputable def out0 : List Frame := []
theorem check0 : run base page0 [initial] = some out0 := by decide +kernel

noncomputable def pages : List (List Op) := [page0]
theorem certified : Certified base pages :=
  ⟨by decide +kernel, .more check0 (.nil)⟩
end Heavy.AllLow.R_182
namespace Heavy.AllLow.R_183
set_option maxHeartbeats 6000000
set_option maxRecDepth 16384
noncomputable def base : List Nat := [5888,16992,43520,49536,52224,61440]

noncomputable def page0 : List Op := [
  .pay ⟨139,[0,0,0,0,0,27,27,27,28,55,28,27,28,27,54,54],30,109,[]⟩
]
noncomputable def out0 : List Frame := []
theorem check0 : run base page0 [initial] = some out0 := by decide +kernel

noncomputable def pages : List (List Op) := [page0]
theorem certified : Certified base pages :=
  ⟨by decide +kernel, .more check0 (.nil)⟩
end Heavy.AllLow.R_183
namespace Heavy.AllLow.R_184
set_option maxHeartbeats 6000000
set_option maxRecDepth 16384
noncomputable def base : List Nat := [5888,24896,35200,43520,52224,61440]

noncomputable def page0 : List Op := [
  .pay ⟨412,[0,0,0,0,0,0,81,156,163,82,82,156,85,84,84,159],90,322,[]⟩
]
noncomputable def out0 : List Frame := []
theorem check0 : run base page0 [initial] = some out0 := by decide +kernel

noncomputable def pages : List (List Op) := [page0]
theorem certified : Certified base pages :=
  ⟨by decide +kernel, .more check0 (.nil)⟩
end Heavy.AllLow.R_184
namespace Heavy.AllLow.R_185
set_option maxHeartbeats 6000000
set_option maxRecDepth 16384
noncomputable def base : List Nat := [5888,24960,33120,43520,52224,61440]

noncomputable def page0 : List Op := [
  .pay ⟨90,[0,0,0,0,0,18,18,5,23,18,18,13,31,31,31,44],23,67,[]⟩
]
noncomputable def out0 : List Frame := []
theorem check0 : run base page0 [initial] = some out0 := by decide +kernel

noncomputable def pages : List (List Op) := [page0]
theorem certified : Certified base pages :=
  ⟨by decide +kernel, .more check0 (.nil)⟩
end Heavy.AllLow.R_185
namespace Heavy.AllLow.R_186
set_option maxHeartbeats 6000000
set_option maxRecDepth 16384
noncomputable def base : List Nat := [5888,24960,33216,43520,52224,61440]

noncomputable def page0 : List Op := [
  .pay ⟨5,[0,0,0,0,0,0,2,2,2,1,1,1,1,1,1,2],1,4,[]⟩
]
noncomputable def out0 : List Frame := []
theorem check0 : run base page0 [initial] = some out0 := by decide +kernel

noncomputable def pages : List (List Op) := [page0]
theorem certified : Certified base pages :=
  ⟨by decide +kernel, .more check0 (.nil)⟩
end Heavy.AllLow.R_186
namespace Heavy.AllLow.R_187
set_option maxHeartbeats 6000000
set_option maxRecDepth 16384
noncomputable def base : List Nat := [5888,33072,33216,43520,52224,61440]

noncomputable def page0 : List Op := [
  .pay ⟨78,[0,0,0,0,9,9,11,11,20,20,20,20,20,20,20,40],18,60,[]⟩
]
noncomputable def out0 : List Frame := []
theorem check0 : run base page0 [initial] = some out0 := by decide +kernel

noncomputable def pages : List (List Op) := [page0]
theorem certified : Certified base pages :=
  ⟨by decide +kernel, .more check0 (.nil)⟩
end Heavy.AllLow.R_187
namespace Heavy.AllLow.R_188
set_option maxHeartbeats 6000000
set_option maxRecDepth 16384
noncomputable def base : List Nat := [5888,33120,41344,51712,52224,61440]

noncomputable def page0 : List Op := [
  .pay ⟨104,[0,0,0,0,0,7,7,7,45,31,31,31,31,7,31,45],28,76,[]⟩
]
noncomputable def out0 : List Frame := []
theorem check0 : run base page0 [initial] = some out0 := by decide +kernel

noncomputable def pages : List (List Op) := [page0]
theorem certified : Certified base pages :=
  ⟨by decide +kernel, .more check0 (.nil)⟩
end Heavy.AllLow.R_188
namespace Heavy.AllLow.R_189
set_option maxHeartbeats 6000000
set_option maxRecDepth 16384
noncomputable def base : List Nat := [5888,33184,33216,43520,52224,61440]

noncomputable def page0 : List Op := [
  .pay ⟨4,[0,0,0,0,0,0,1,1,1,1,1,1,1,1,1,2],1,3,[]⟩
]
noncomputable def out0 : List Frame := []
theorem check0 : run base page0 [initial] = some out0 := by decide +kernel

noncomputable def pages : List (List Op) := [page0]
theorem certified : Certified base pages :=
  ⟨by decide +kernel, .more check0 (.nil)⟩
end Heavy.AllLow.R_189
namespace Heavy.AllLow.R_190
set_option maxHeartbeats 6000000
set_option maxRecDepth 16384
noncomputable def base : List Nat := [5888,35200,36960,43520,52224,61440]

noncomputable def page0 : List Op := [
  .pay ⟨56,[0,0,0,0,0,1,1,13,13,13,13,13,27,13,13,27],16,40,[]⟩
]
noncomputable def out0 : List Frame := []
theorem check0 : run base page0 [initial] = some out0 := by decide +kernel

noncomputable def pages : List (List Op) := [page0]
theorem certified : Certified base pages :=
  ⟨by decide +kernel, .more check0 (.nil)⟩
end Heavy.AllLow.R_190
namespace Heavy.AllLow.R_191
set_option maxHeartbeats 6000000
set_option maxRecDepth 16384
noncomputable def base : List Nat := [6156,6192,10432,11008,52224,61440]

noncomputable def page0 : List Op := [
  .pay ⟨47,[0,0,6,6,6,6,6,6,6,6,17,23,12,12,17,17],6,40,[6147,10243]⟩
]
noncomputable def out0 : List Frame := []
theorem check0 : run base page0 [initial] = some out0 := by decide +kernel

noncomputable def pages : List (List Op) := [page0]
theorem certified : Certified base pages :=
  ⟨by decide +kernel, .more check0 (.nil)⟩
end Heavy.AllLow.R_191
namespace Heavy.AllLow.R_192
set_option maxHeartbeats 6000000
set_option maxRecDepth 16384
noncomputable def base : List Nat := [6168,6240,6528,43520,52224,61440]

noncomputable def page0 : List Op := [
  .pay ⟨31,[0,0,0,3,3,3,3,3,3,7,7,16,9,7,7,14],8,23,[]⟩
]
noncomputable def out0 : List Frame := []
theorem check0 : run base page0 [initial] = some out0 := by decide +kernel

noncomputable def pages : List (List Op) := [page0]
theorem certified : Certified base pages :=
  ⟨by decide +kernel, .more check0 (.nil)⟩
end Heavy.AllLow.R_192
namespace Heavy.AllLow.R_193
set_option maxHeartbeats 6000000
set_option maxRecDepth 16384
noncomputable def base : List Nat := [6168,10336,35200,45568,52224,61440]

noncomputable def page0 : List Op := [
  .pay ⟨133,[0,0,0,18,18,18,18,12,12,0,18,48,49,49,49,61],36,97,[]⟩
]
noncomputable def out0 : List Frame := []
theorem check0 : run base page0 [initial] = some out0 := by decide +kernel

noncomputable def pages : List (List Op) := [page0]
theorem certified : Certified base pages :=
  ⟨by decide +kernel, .more check0 (.nil)⟩
end Heavy.AllLow.R_193
namespace Heavy.AllLow.R_194
set_option maxHeartbeats 6000000
set_option maxRecDepth 16384
noncomputable def base : List Nat := [6168,26688,35200,36352,36960,61440]

noncomputable def page0 : List Op := [
  .pay ⟨38,[0,0,0,4,4,10,10,3,3,3,3,16,14,10,10,16],8,30,[]⟩
]
noncomputable def out0 : List Frame := []
theorem check0 : run base page0 [initial] = some out0 := by decide +kernel

noncomputable def pages : List (List Op) := [page0]
theorem certified : Certified base pages :=
  ⟨by decide +kernel, .more check0 (.nil)⟩
end Heavy.AllLow.R_194
namespace Heavy.AllLow.R_195
set_option maxHeartbeats 6000000
set_option maxRecDepth 16384
noncomputable def base : List Nat := [6168,35200,36960,43520,52224,61440]

noncomputable def page0 : List Op := [
  .pay ⟨44,[0,0,0,9,9,4,4,1,1,9,9,19,13,9,9,23],12,32,[]⟩
]
noncomputable def out0 : List Frame := []
theorem check0 : run base page0 [initial] = some out0 := by decide +kernel

noncomputable def pages : List (List Op) := [page0]
theorem certified : Certified base pages :=
  ⟨by decide +kernel, .more check0 (.nil)⟩
end Heavy.AllLow.R_195
namespace Heavy.AllLow.R_196
set_option maxHeartbeats 6000000
set_option maxRecDepth 16384
noncomputable def base : List Nat := [6184,26688,35200,36352,49200,61440]

noncomputable def page0 : List Op := [
  .bundle [9504,8992,9376,8864] 9504 ⟨170,[0,0,0,32,18,41,46,23,23,23,23,69,32,55,64,55],28,142,[]⟩,
  .enter 34822,
  .pay ⟨36,[2,5,5,10,5,10,5,5,5,5,5,13,10,10,10,13],1,30,[]⟩,
  .image [1,0,2,3,4,5,6,7,8,9,10,11,12,13,14,15] [34822],
  .image [0,2,1,3,4,5,6,7,8,9,10,11,12,13,14,15] [34821],
  .bundle [18438,18435,18437] 18438 ⟨170,[20,20,20,48,20,48,28,27,27,27,27,62,48,48,48,54],0,150,[]⟩,
  .enter 32844,
  .pay ⟨77,[0,0,11,17,11,17,17,10,10,10,10,26,17,17,28,31],12,65,[]⟩,
  .image [0,2,1,3,4,5,6,7,8,9,10,11,12,13,14,15] [32844],
  .image [1,0,2,3,4,5,6,7,8,9,10,11,12,13,14,15] [32842],
  .enter 6162,
  .pay ⟨625,[0,92,0,92,96,96,103,69,69,69,69,253,184,195,199,234],104,521,[]⟩,
  .image [1,0,2,3,4,5,6,7,8,9,10,11,12,13,14,15] [6162],
  .image [0,2,1,3,4,5,6,7,8,9,10,11,12,13,14,15] [6162],
  .bundle [17672,17160,17544,17032] 17672 ⟨281,[0,0,0,54,17,71,89,35,35,35,35,124,54,89,106,87],51,230,[]⟩,
  .pay ⟨154,[0,0,0,34,11,40,35,17,17,17,17,69,40,46,52,51],34,126,[]⟩
]
noncomputable def out0 : List Frame := []
theorem check0 : run base page0 [initial] = some out0 := by decide +kernel

noncomputable def pages : List (List Op) := [page0]
theorem certified : Certified base pages :=
  ⟨by decide +kernel, .more check0 (.nil)⟩
end Heavy.AllLow.R_196
namespace Heavy.AllLow.R_197
set_option maxHeartbeats 6000000
set_option maxRecDepth 16384
noncomputable def base : List Nat := [6192,6336,36352,38144,59392,61440]

noncomputable def page0 : List Op := [
  .pay ⟨16,[0,0,0,0,2,2,3,3,1,1,2,6,6,5,5,7],4,12,[]⟩
]
noncomputable def out0 : List Frame := []
theorem check0 : run base page0 [initial] = some out0 := by decide +kernel

noncomputable def pages : List (List Op) := [page0]
theorem certified : Certified base pages :=
  ⟨by decide +kernel, .more check0 (.nil)⟩
end Heavy.AllLow.R_197
namespace Heavy.AllLow.R_198
set_option maxHeartbeats 6000000
set_option maxRecDepth 16384
noncomputable def base : List Nat := [6192,9256,10432,11008,52224,61440]

noncomputable def page0 : List Op := [
  .pay ⟨74,[0,0,0,7,13,20,7,7,13,13,20,33,20,27,20,20],14,60,[]⟩
]
noncomputable def out0 : List Frame := []
theorem check0 : run base page0 [initial] = some out0 := by decide +kernel

noncomputable def pages : List (List Op) := [page0]
theorem certified : Certified base pages :=
  ⟨by decide +kernel, .more check0 (.nil)⟩
end Heavy.AllLow.R_198
namespace Heavy.AllLow.R_199
set_option maxHeartbeats 6000000
set_option maxRecDepth 16384
noncomputable def base : List Nat := [6192,10432,11008,33440,52224,61440]

noncomputable def page0 : List Op := [
  .pay ⟨290,[0,0,0,0,57,74,36,53,36,53,93,129,57,72,93,110],51,239,[]⟩
]
noncomputable def out0 : List Frame := []
theorem check0 : run base page0 [initial] = some out0 := by decide +kernel

noncomputable def pages : List (List Op) := [page0]
theorem certified : Certified base pages :=
  ⟨by decide +kernel, .more check0 (.nil)⟩
end Heavy.AllLow.R_199
namespace Heavy.AllLow.R_200
set_option maxHeartbeats 6000000
set_option maxRecDepth 16384
noncomputable def base : List Nat := [6192,10432,19200,45568,52224,61440]

noncomputable def page0 : List Op := [
  .pay ⟨83,[0,0,0,0,7,7,7,7,24,24,0,38,31,31,24,24],21,62,[]⟩
]
noncomputable def out0 : List Frame := []
theorem check0 : run base page0 [initial] = some out0 := by decide +kernel

noncomputable def pages : List (List Op) := [page0]
theorem certified : Certified base pages :=
  ⟨by decide +kernel, .more check0 (.nil)⟩
end Heavy.AllLow.R_200
namespace Heavy.AllLow.R_201
set_option maxHeartbeats 6000000
set_option maxRecDepth 16384
noncomputable def base : List Nat := [6192,10432,36352,45312,52224,61440]

noncomputable def page0 : List Op := [
  .pay ⟨14,[0,0,0,0,2,2,2,2,0,0,3,5,5,5,6,6],4,10,[]⟩
]
noncomputable def out0 : List Frame := []
theorem check0 : run base page0 [initial] = some out0 := by decide +kernel

noncomputable def pages : List (List Op) := [page0]
theorem certified : Certified base pages :=
  ⟨by decide +kernel, .more check0 (.nil)⟩
end Heavy.AllLow.R_201
namespace Heavy.AllLow.R_202
set_option maxHeartbeats 6000000
set_option maxRecDepth 16384
noncomputable def base : List Nat := [6192,11328,36352,45184,51456,61440]

noncomputable def page0 : List Op := [
  .pay ⟨155,[0,0,0,0,32,32,32,0,32,2,34,66,51,51,51,53],38,117,[]⟩
]
noncomputable def out0 : List Frame := []
theorem check0 : run base page0 [initial] = some out0 := by decide +kernel

noncomputable def pages : List (List Op) := [page0]
theorem certified : Certified base pages :=
  ⟨by decide +kernel, .more check0 (.nil)⟩
end Heavy.AllLow.R_202
namespace Heavy.AllLow.R_203
set_option maxHeartbeats 6000000
set_option maxRecDepth 16384
noncomputable def base : List Nat := [6192,11392,21568,36352,51456,61440]

noncomputable def page0 : List Op := [
  .pay ⟨32,[0,0,0,0,5,5,5,5,5,5,10,15,10,5,10,10],7,25,[]⟩
]
noncomputable def out0 : List Frame := []
theorem check0 : run base page0 [initial] = some out0 := by decide +kernel

noncomputable def pages : List (List Op) := [page0]
theorem certified : Certified base pages :=
  ⟨by decide +kernel, .more check0 (.nil)⟩
end Heavy.AllLow.R_203
namespace Heavy.AllLow.R_204
set_option maxHeartbeats 6000000
set_option maxRecDepth 16384
noncomputable def base : List Nat := [6192,11392,36352,37056,51456,61440]

noncomputable def page0 : List Op := [
  .pay ⟨43,[0,0,0,0,5,5,6,11,5,6,11,16,17,11,11,17],10,33,[]⟩
]
noncomputable def out0 : List Frame := []
theorem check0 : run base page0 [initial] = some out0 := by decide +kernel

noncomputable def pages : List (List Op) := [page0]
theorem certified : Certified base pages :=
  ⟨by decide +kernel, .more check0 (.nil)⟩
end Heavy.AllLow.R_204
namespace Heavy.AllLow.R_205
set_option maxHeartbeats 6000000
set_option maxRecDepth 16384
noncomputable def base : List Nat := [6192,18816,37184,43520,52224,61440]

noncomputable def page0 : List Op := [
  .pay ⟨283,[0,0,0,0,73,73,30,45,47,45,28,118,103,73,73,103],62,221,[]⟩
]
noncomputable def out0 : List Frame := []
theorem check0 : run base page0 [initial] = some out0 := by decide +kernel

noncomputable def pages : List (List Op) := [page0]
theorem certified : Certified base pages :=
  ⟨by decide +kernel, .more check0 (.nil)⟩
end Heavy.AllLow.R_205
namespace Heavy.AllLow.R_206
set_option maxHeartbeats 6000000
set_option maxRecDepth 16384
noncomputable def base : List Nat := [6192,21568,26752,36096,36352,61440]

noncomputable def page0 : List Op := [
  .pay ⟨55,[0,0,0,0,13,13,4,13,0,13,17,26,17,13,17,13],12,43,[]⟩
]
noncomputable def out0 : List Frame := []
theorem check0 : run base page0 [initial] = some out0 := by decide +kernel

noncomputable def pages : List (List Op) := [page0]
theorem certified : Certified base pages :=
  ⟨by decide +kernel, .more check0 (.nil)⟩
end Heavy.AllLow.R_206
namespace Heavy.AllLow.R_207
set_option maxHeartbeats 6000000
set_option maxRecDepth 16384
noncomputable def base : List Nat := [6192,26752,36096,36352,37056,61440]

noncomputable def page0 : List Op := [
  .pay ⟨43,[0,0,0,0,6,6,11,11,3,3,6,17,17,11,11,17],9,34,[]⟩
]
noncomputable def out0 : List Frame := []
theorem check0 : run base page0 [initial] = some out0 := by decide +kernel

noncomputable def pages : List (List Op) := [page0]
theorem certified : Certified base pages :=
  ⟨by decide +kernel, .more check0 (.nil)⟩
end Heavy.AllLow.R_207
namespace Heavy.AllLow.R_208
set_option maxHeartbeats 6000000
set_option maxRecDepth 16384
noncomputable def base : List Nat := [6192,27648,35008,36352,53504,61440]

noncomputable def page0 : List Op := [
  .pay ⟨20,[0,0,0,0,2,2,2,2,0,5,6,9,7,6,6,7],5,15,[]⟩
]
noncomputable def out0 : List Frame := []
theorem check0 : run base page0 [initial] = some out0 := by decide +kernel

noncomputable def pages : List (List Op) := [page0]
theorem certified : Certified base pages :=
  ⟨by decide +kernel, .more check0 (.nil)⟩
end Heavy.AllLow.R_208
namespace Heavy.AllLow.R_209
set_option maxHeartbeats 6000000
set_option maxRecDepth 16384
noncomputable def base : List Nat := [6224,11392,36352,41056,51456,61440]

noncomputable def page0 : List Op := [
  .pay ⟨55,[0,0,0,0,13,4,17,13,13,0,13,26,13,17,13,17],12,43,[]⟩
]
noncomputable def out0 : List Frame := []
theorem check0 : run base page0 [initial] = some out0 := by decide +kernel

noncomputable def pages : List (List Op) := [page0]
theorem certified : Certified base pages :=
  ⟨by decide +kernel, .more check0 (.nil)⟩
end Heavy.AllLow.R_209
namespace Heavy.AllLow.R_210
set_option maxHeartbeats 6000000
set_option maxRecDepth 16384
noncomputable def base : List Nat := [6224,26752,36096,36352,49248,61440]

noncomputable def page0 : List Op := [
  .pay ⟨55,[0,0,0,0,13,4,17,13,0,13,13,26,13,13,17,17],12,43,[]⟩
]
noncomputable def out0 : List Frame := []
theorem check0 : run base page0 [initial] = some out0 := by decide +kernel

noncomputable def pages : List (List Op) := [page0]
theorem certified : Certified base pages :=
  ⟨by decide +kernel, .more check0 (.nil)⟩
end Heavy.AllLow.R_210
namespace Heavy.AllLow.R_211
set_option maxHeartbeats 6000000
set_option maxRecDepth 16384
noncomputable def base : List Nat := [6224,33120,37248,43520,52224,61440]

noncomputable def page0 : List Op := [
  .pay ⟨153,[0,0,0,0,31,10,41,10,20,31,31,62,41,31,31,82],40,113,[]⟩
]
noncomputable def out0 : List Frame := []
theorem check0 : run base page0 [initial] = some out0 := by decide +kernel

noncomputable def pages : List (List Op) := [page0]
theorem certified : Certified base pages :=
  ⟨by decide +kernel, .more check0 (.nil)⟩
end Heavy.AllLow.R_211
namespace Heavy.AllLow.R_212
set_option maxHeartbeats 6000000
set_option maxRecDepth 16384
noncomputable def base : List Nat := [6224,33888,36352,37248,59392,61440]

noncomputable def page0 : List Op := [
  .pay ⟨286,[0,0,0,0,77,18,95,24,24,18,36,95,101,77,77,137],72,214,[]⟩
]
noncomputable def out0 : List Frame := []
theorem check0 : run base page0 [initial] = some out0 := by decide +kernel

noncomputable def pages : List (List Op) := [page0]
theorem certified : Certified base pages :=
  ⟨by decide +kernel, .more check0 (.nil)⟩
end Heavy.AllLow.R_212
namespace Heavy.AllLow.R_213
set_option maxHeartbeats 6000000
set_option maxRecDepth 16384
noncomputable def base : List Nat := [6224,35200,36352,40984,49248,61440]

noncomputable def page0 : List Op := [
  .enter 32790,
  .pay ⟨510,[60,68,68,68,136,76,136,81,81,81,81,162,136,144,152,186],0,450,[]⟩,
  .image [1,0,2,3,4,5,6,7,8,9,10,11,12,13,14,15] [32790],
  .image [0,1,2,5,6,3,4,7,8,9,10,11,12,14,13,15] [32789,32790],
  .image [0,2,1,3,4,5,6,7,8,9,10,11,12,13,14,15] [32789,32837],
  .enter 33345,
  .enter 34822,
  .pay ⟨16,[1,2,2,2,4,2,5,2,2,3,2,6,4,4,4,6],1,13,[]⟩,
  .pay ⟨779,[69,0,0,138,188,69,188,96,96,138,69,215,188,276,207,372],150,629,[36870]⟩,
  .image [0,1,2,3,4,5,6,7,8,10,9,11,12,13,14,15] [33345],
  .image [1,0,2,3,4,5,6,7,8,9,10,11,12,13,14,15] [33345,33857],
  .image [0,1,2,5,6,3,4,7,8,9,10,11,12,14,13,15] [33346,33858],
  .image [0,1,2,3,4,5,6,9,10,7,8,11,12,13,14,15] [33298,33346,33810,33858],
  .image [0,2,1,3,4,5,6,7,8,9,10,11,12,13,14,15] [32914,32962,33042,33090,33298,33346,33810,33858],
  .enter 32865,
  .enter 34822,
  .pay ⟨210,[30,30,30,34,34,32,62,31,31,31,31,62,52,56,54,86],0,180,[]⟩,
  .pay ⟨17,[2,0,0,3,4,3,4,2,2,2,2,5,4,6,4,8],3,14,[36870]⟩,
  .image [1,0,2,3,4,5,6,7,8,9,10,11,12,13,14,15] [32865],
  .image [0,1,2,5,6,3,4,7,8,9,10,11,12,14,13,15] [32866],
  .image [0,2,1,3,4,5,6,7,8,9,10,11,12,13,14,15] [32794,32866],
  .enter 18449,
  .pay ⟨11,[2,0,0,1,3,2,2,1,1,1,1,4,2,3,4,5],2,9,[]⟩,
  .image [1,0,2,3,4,5,6,7,8,9,10,11,12,13,14,15] [18449],
  .image [0,1,2,5,6,3,4,7,8,9,10,11,12,14,13,15] [18449,18450],
  .image [0,2,1,3,4,5,6,7,8,9,10,11,12,13,14,15] [10306,18450],
  .bundle [17040,17168,17552,17680] 17040 ⟨856,[0,0,0,258,277,54,178,105,105,105,105,229,172,306,207,417],162,694,[]⟩,
  .image [0,1,2,5,6,3,4,7,8,9,10,11,12,14,13,15] [17040,17168,17552,17680],
  .enter 34819,
  .pay ⟨36,[5,5,2,5,10,5,10,5,5,5,5,13,10,10,10,13],1,30,[]⟩,
  .image [0,2,1,3,4,5,6,7,8,9,10,11,12,13,14,15] [34819],
  .image [1,0,2,3,4,5,6,7,8,9,10,11,12,13,14,15] [34821],
  .enter 36867,
  .pay ⟨527,[71,71,0,94,110,94,110,71,71,71,71,158,149,156,156,227],48,447,[32820,32844]⟩,
  .image [0,2,1,3,4,5,6,7,8,9,10,11,12,13,14,15] [36867],
  .image [1,0,2,3,4,5,6,7,8,9,10,11,12,13,14,15] [36869],
  .enter 18441,
  .enter 10274,
  .pay ⟨240,[43,43,0,54,54,54,54,35,35,35,35,78,54,65,65,92],8,197,[]⟩,
  .image [0,2,1,3,4,5,6,7,8,9,10,11,12,13,14,15] [10274],
  .enter 10273,
  .pay ⟨102,[24,0,0,24,20,24,20,9,9,9,9,42,20,24,24,42],16,90,[]⟩,
  .bundle [18442,18444] 18442 ⟨503,[60,60,60,120,113,99,113,75,75,75,75,164,113,99,159,189],21,437,[]⟩,
  .pay ⟨353,[12,0,0,49,82,61,82,37,37,37,37,107,82,98,110,172],87,303,[6184]⟩,
  .image [1,0,2,3,4,5,6,7,8,9,10,11,12,13,14,15] [18441],
  .image [0,1,2,5,6,3,4,7,8,9,10,11,12,14,13,15] [18441,18442],
  .image [0,2,1,3,4,5,6,7,8,9,10,11,12,13,14,15] [10274,18442],
  .pay ⟨485,[0,0,0,71,114,71,114,50,50,50,50,143,114,142,142,242],129,406,[6184]⟩
]
noncomputable def out0 : List Frame := []
theorem check0 : run base page0 [initial] = some out0 := by decide +kernel

noncomputable def pages : List (List Op) := [page0]
theorem certified : Certified base pages :=
  ⟨by decide +kernel, .more check0 (.nil)⟩
end Heavy.AllLow.R_213
namespace Heavy.AllLow.R_214
set_option maxHeartbeats 6000000
set_option maxRecDepth 16384
noncomputable def base : List Nat := [6240,6528,9536,43520,52224,61440]

noncomputable def page0 : List Op := [
  .pay ⟨205,[0,0,0,0,0,24,43,24,43,57,43,81,57,76,33,90],48,157,[]⟩
]
noncomputable def out0 : List Frame := []
theorem check0 : run base page0 [initial] = some out0 := by decide +kernel

noncomputable def pages : List (List Op) := [page0]
theorem certified : Certified base pages :=
  ⟨by decide +kernel, .more check0 (.nil)⟩
end Heavy.AllLow.R_214
namespace Heavy.AllLow.R_215
set_option maxHeartbeats 6000000
set_option maxRecDepth 16384
noncomputable def base : List Nat := [6240,6528,22016,36352,59392,61440]

noncomputable def page0 : List Op := [
  .pay ⟨8,[0,0,0,0,0,1,1,1,1,1,1,3,3,3,3,3],2,6,[]⟩
]
noncomputable def out0 : List Frame := []
theorem check0 : run base page0 [initial] = some out0 := by decide +kernel

noncomputable def pages : List (List Op) := [page0]
theorem certified : Certified base pages :=
  ⟨by decide +kernel, .more check0 (.nil)⟩
end Heavy.AllLow.R_215
namespace Heavy.AllLow.R_216
set_option maxHeartbeats 6000000
set_option maxRecDepth 16384
noncomputable def base : List Nat := [6240,6528,33104,43520,52224,61440]

noncomputable def page0 : List Op := [
  .pay ⟨190,[0,0,0,0,32,31,35,31,35,28,28,62,62,56,56,88],40,150,[]⟩
]
noncomputable def out0 : List Frame := []
theorem check0 : run base page0 [initial] = some out0 := by decide +kernel

noncomputable def pages : List (List Op) := [page0]
theorem certified : Certified base pages :=
  ⟨by decide +kernel, .more check0 (.nil)⟩
end Heavy.AllLow.R_216
