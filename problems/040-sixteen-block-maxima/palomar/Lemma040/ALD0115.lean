module

public import Lemma040.Route

@[expose] public section

namespace Heavy.AllLow.R_115
set_option maxHeartbeats 6000000
set_option maxRecDepth 16384
noncomputable def base : List Nat := [5696,16832,35456,41728,52224,61440]

noncomputable def page0 : List Op := [
  .enter 32872,
  .enter 6408,
  .pay ⟨97,[0,0,0,26,0,0,30,15,26,26,15,26,26,22,26,37],19,78,[]⟩,
  .image [0,1,2,5,4,3,6,7,8,9,10,11,12,13,14,15] [6408],
  .image [0,1,2,3,4,5,6,8,7,9,12,13,10,11,14,15] [6408,6432],
  .enter 16930,
  .enter 32850,
  .pay ⟨37,[0,6,0,5,5,6,12,7,7,11,7,7,7,7,11,14],5,32,[]⟩,
  .image [0,1,4,3,2,5,6,7,8,9,10,11,12,13,14,15] [32850],
  .image [2,1,0,3,4,5,6,7,8,9,10,11,12,13,14,15] [32838],
  .enter 16908,
  .pay ⟨55,[0,9,9,9,0,9,13,11,11,20,11,9,11,9,20,18],6,49,[]⟩,
  .image [2,1,0,3,4,5,6,7,8,9,10,11,12,13,14,15] [16908],
  .image [0,1,4,3,2,5,6,7,8,9,10,11,12,13,14,15] [16908],
  .pay ⟨287,[0,51,0,27,0,78,80,52,52,103,52,51,52,51,103,102],54,257,[10306]⟩,
  .image [0,1,2,5,4,3,6,7,8,9,10,11,12,13,14,15] [16930],
  .image [1,0,2,3,4,5,6,7,8,9,10,11,12,13,14,15] [16906,16930],
  .image [0,2,1,3,4,5,6,7,8,9,10,11,12,13,14,15] [16906,16930],
  .image [0,1,4,3,2,5,6,7,8,9,10,11,12,13,14,15] [16908,16932],
  .enter 10305,
  .enter 32850,
  .pay ⟨133,[24,19,0,19,19,19,43,27,27,30,30,33,30,33,36,47],5,109,[]⟩,
  .image [0,2,1,3,4,5,6,7,8,9,10,11,12,13,14,15] [32850],
  .image [0,1,4,3,2,5,6,7,8,9,10,11,12,13,14,15] [32850],
  .bundle [32849,33345,33360,49217,49232,16961,16976,49665] 32849 ⟨254,[39,0,0,30,39,30,95,39,39,65,47,60,47,60,81,90],39,215,[]⟩,
  .image [0,1,4,3,2,5,6,7,8,9,10,11,12,13,14,15] [16976,32849,33360,49232],
  .image [0,2,1,3,4,5,6,7,8,9,10,11,12,13,14,15] [16964,32837,33348,49220],
  .enter 33921,
  .pay ⟨32,[9,0,0,3,0,3,11,9,5,7,9,4,5,5,7,15],6,29,[]⟩,
  .image [0,1,2,3,4,5,6,8,7,9,12,13,10,11,14,15] [33921],
  .bundle [33409,32961,41600,33857,41025,42112,50177,9408] 33409 ⟨58,[12,0,0,6,0,6,22,12,9,13,16,12,7,12,15,24],12,46,[]⟩,
  .image [0,1,2,3,4,5,6,8,7,9,12,13,10,11,14,15] [9408,32961,33409,33857,41025,42112,50177],
  .enter 10308,
  .enter 32880,
  .pay ⟨137,[15,0,15,15,15,30,50,28,28,31,28,36,28,36,31,42],15,0,[]⟩,
  .image [0,1,2,5,4,3,6,7,8,9,10,11,12,13,14,15] [32880],
  .image [0,4,2,3,1,5,6,7,8,9,10,11,12,13,14,15] [32856,32880],
  .pay ⟨1126,[57,0,57,161,0,161,445,194,194,293,194,312,194,312,293,359],265,998,[]⟩,
  .image [0,2,1,3,4,5,6,7,8,9,10,11,12,13,14,15] [10308],
  .image [0,1,4,3,2,5,6,7,8,9,10,11,12,13,14,15] [10308],
  .bundle [11328,10560] 11328 ⟨29,[0,0,0,1,0,1,11,3,9,6,9,9,3,9,6,11],7,22,[]⟩,
  .image [0,1,2,3,4,5,6,8,7,9,12,13,10,11,14,15] [10560,11328],
  .enter 32841,
  .pay ⟨271,[51,0,0,78,0,27,112,42,42,67,46,54,46,54,75,108],51,247,[]⟩,
  .image [0,1,2,5,4,3,6,7,8,9,10,11,12,13,14,15] [32841],
  .enter 42240,
  .pay ⟨44,[0,0,0,0,0,0,12,5,19,11,14,7,7,14,8,21],11,33,[]⟩,
  .image [0,1,2,3,4,5,6,8,7,9,12,13,10,11,14,15] [42240],
  .image [0,1,2,3,4,5,6,10,12,14,7,11,8,13,9,15] [39040,42240],
  .enter 32856,
  .pay ⟨149,[18,0,0,36,18,18,56,26,26,33,30,36,30,36,41,54],21,128,[]⟩,
  .image [0,1,2,5,4,3,6,7,8,9,10,11,12,13,14,15] [32856],
  .image [0,1,4,3,2,5,6,7,8,9,10,11,12,13,14,15] [32856,32880],
  .image [0,2,1,3,4,5,6,7,8,9,10,11,12,13,14,15] [32844,32868],
  .enter 32964,
  .pay ⟨892,[46,0,222,49,0,49,317,222,173,238,193,147,144,271,180,372],157,784,[]⟩,
  .image [0,2,1,3,4,5,6,7,8,9,10,11,12,13,14,15] [32964],
  .image [0,1,2,3,4,5,6,8,7,9,12,13,10,11,14,15] [32962,32964],
  .image [0,1,2,3,4,5,6,10,12,14,7,11,8,13,9,15] [32962,32964,33090,33092],
  .image [0,1,4,3,2,5,6,7,8,9,10,11,12,13,14,15] [32964,33092,33860,36932],
  .enter 35968,
  .pay ⟨88,[0,0,0,0,0,0,24,28,17,19,28,32,17,10,19,42],22,66,[]⟩,
  .image [0,1,2,3,4,5,6,8,7,9,12,13,10,11,14,15] [35968],
  .enter 34882,
  .pay ⟨360,[0,126,0,6,0,6,132,61,82,80,71,132,77,33,85,165],63,303,[]⟩
]
noncomputable def out0 : List Frame := [⟨[10305,32872],[],[45312,35968,32976,33104,33872,36944,33858,33860,36930,36932,33090,33092,32962,32964,32842,32866,32844,32868,32880,32856,36096,45184,39040,42240,32865,32841,10432,14400,11328,10560,10320,10306,10308,6464,33089,33537,36929,34881,39168,53249,33409,32961,41600,33857,41025,42112,50177,9408,37121,33921,16962,32835,33346,49218,16964,32837,33348,49220,32849,33345,33360,49217,49232,16961,16976,49665,32838,32852,32850,16920,16944,16908,16932,16905,16929,16906,16930,9352,9376,6432,6408],[34882]⟩,⟨[32872],[],[16920,16944,16908,16932,16905,16929,16906,16930,9352,9376,6432,6408],[10305]⟩,⟨[],[],[],[32872]⟩]
theorem check0 : run base page0 [initial] = some out0 := by decide +kernel

noncomputable def page1 : List Op := [
  .image [0,2,1,3,4,5,6,7,8,9,10,11,12,13,14,15] [34882],
  .image [0,1,2,3,4,5,6,8,7,9,12,13,10,11,14,15] [34882,34884],
  .image [0,1,4,3,2,5,6,7,8,9,10,11,12,13,14,15] [34884,41028],
  .bundle [25096,18952,25120,18976] 25096 ⟨341,[0,0,0,63,0,63,107,64,64,106,64,84,64,84,106,105],66,338,[]⟩,
  .bundle [10312,10336] 10312 ⟨7,[0,0,0,1,0,1,3,1,1,2,1,2,1,2,2,2],2,7,[]⟩,
  .enter 34049,
  .enter 36993,
  .enter 6424,
  .enter 16907,
  .enter 9356,
  .pay ⟨159,[18,18,18,36,18,18,48,29,32,37,37,36,37,39,50,57],0,0,[]⟩,
  .pay ⟨60,[14,9,0,18,9,9,21,11,14,14,11,14,14,11,14,21],0,0,[]⟩,
  .image [0,2,1,3,4,5,6,7,8,9,10,11,12,13,14,15] [16907],
  .enter 9356,
  .pay ⟨60,[11,0,9,18,9,9,21,14,14,11,14,14,14,14,11,21],0,0,[]⟩,
  .image [0,2,1,3,4,5,6,7,8,9,10,11,12,13,14,15] [9356],
  .pay ⟨201,[36,18,18,36,36,36,60,42,49,43,47,47,51,40,50,69],0,0,[]⟩,
  .image [0,1,2,5,4,3,6,7,8,9,10,11,12,13,14,15] [6424],
  .image [0,1,4,3,2,5,6,7,8,9,10,11,12,13,14,15] [6424,6448],
  .image [0,1,2,3,4,5,6,12,10,14,8,13,7,11,9,15] [6412,6424,6436,6448],
  .image [0,2,1,3,4,5,6,7,8,9,10,11,12,13,14,15] [6412,6436,9356,9380],
  .pay ⟨51,[10,5,5,10,5,10,17,10,10,12,11,10,11,10,14,19],0,0,[]⟩,
  .pay ⟨22,[0,0,0,3,0,3,7,3,4,5,6,5,4,4,8,9],6,22,[]⟩,
  .image [0,1,2,3,4,5,6,8,7,9,12,13,10,11,14,15] [34049],
  .pay ⟨149,[0,0,0,21,0,21,53,24,24,38,29,33,29,33,48,54],42,149,[]⟩,
  .image [1,0,2,3,4,5,6,7,8,9,10,11,12,13,14,15] [10305],
  .image [0,2,1,3,4,5,6,7,8,9,10,11,12,13,14,15] [10306],
  .image [0,1,4,3,2,5,6,7,8,9,10,11,12,13,14,15] [10308],
  .enter 32837,
  .enter 32850,
  .pay ⟨556,[75,75,75,84,75,84,184,97,97,144,114,111,114,111,178,204],0,490,[]⟩,
  .pay ⟨73,[6,0,6,6,0,6,22,11,11,17,17,18,17,18,29,30],15,58,[]⟩,
  .image [1,0,2,3,4,5,6,7,8,9,10,11,12,13,14,15] [32837],
  .image [0,1,4,3,2,5,6,7,8,9,10,11,12,13,14,15] [32837,32838],
  .image [0,2,1,3,4,5,6,7,8,9,10,11,12,13,14,15] [32837,32850],
  .enter 16961,
  .pay ⟨145,[45,0,0,9,0,9,63,18,18,54,18,27,18,27,54,54],28,126,[]⟩,
  .enter 37121,
  .pay ⟨287,[71,0,0,28,0,28,89,50,82,66,50,39,82,32,66,142],56,242,[]⟩,
  .image [1,0,2,3,4,5,6,7,8,9,10,11,12,13,14,15] [37121],
  .image [0,1,2,3,4,5,6,8,7,9,12,13,10,11,14,15] [37121,37122],
  .image [0,2,1,3,4,5,6,7,8,9,10,11,12,13,14,15] [33922,37122],
  .image [0,1,4,3,2,5,6,7,8,9,10,11,12,13,14,15] [33924,37124],
  .enter 36993,
  .enter 34050,
  .pay ⟨517,[51,51,0,78,0,78,148,120,123,106,130,78,133,84,126,213],105,439,[]⟩,
  .image [0,2,1,3,4,5,6,7,8,9,10,11,12,13,14,15] [34050],
  .image [0,1,4,3,2,5,6,7,8,9,10,11,12,13,14,15] [34052],
  .enter 32841,
  .pay ⟨195,[21,0,0,36,0,15,63,41,31,48,32,25,52,35,60,81],51,159,[]⟩,
  .image [0,1,2,5,4,3,6,7,8,9,10,11,12,13,14,15] [32841],
  .bundle [34056,34080] 34056 ⟨21,[0,0,0,3,0,3,6,4,4,5,5,3,5,3,7,9],6,18,[]⟩,
  .enter 32842,
  .pay ⟨63,[6,6,0,12,0,6,20,12,12,14,14,12,15,13,19,25],12,51,[]⟩,
  .image [0,1,2,5,4,3,6,7,8,9,10,11,12,13,14,15] [32842],
  .image [0,2,1,3,4,5,6,7,8,9,10,11,12,13,14,15] [32842,32866],
  .image [0,1,4,3,2,5,6,7,8,9,10,11,12,13,14,15] [32844,32868],
  .enter 33089,
  .pay ⟨65,[24,0,0,2,0,2,26,16,24,11,10,10,18,2,17,28],11,54,[]⟩,
  .image [0,1,2,3,4,5,6,12,10,14,8,13,7,11,9,15] [33089],
  .enter 50178,
  .pay ⟨216,[21,21,0,33,0,33,63,55,37,56,47,30,50,36,61,87],45,180,[]⟩,
  .image [0,1,2,3,4,5,6,12,10,14,8,13,7,11,9,15] [50178],
  .image [0,2,1,3,4,5,6,7,8,9,10,11,12,13,14,15] [33538,50178],
  .image [0,1,4,3,2,5,6,7,8,9,10,11,12,13,14,15] [33540,50180]
]
noncomputable def out1 : List Frame := [⟨[36993,32872],[],[33857,33089,32856,32880,32844,32868,32866,32842,34056,34080,32865,32841,34064,34052,34050,33936,37136,33924,37124,33921,33922,37122,37121,16961,32835,32852,32849,32850,32838,32837,10320,10308,10306,10305,16920,16944,16908,16932,16905,16929,16906,16930,9352,9376,6432,6408],[33552,50192,33540,50180,33538,50178]⟩,⟨[32872],[],[33936,37136,33924,37124,33921,33922,37122,37121,16961,32835,32852,32849,32850,32838,32837,10320,10308,10306,10305,16920,16944,16908,16932,16905,16929,16906,16930,9352,9376,6432,6408],[36993]⟩,⟨[],[],[],[32872]⟩]
theorem check1 : run base page1 out0 = some out1 := by decide +kernel

noncomputable def page2 : List Op := [
  .bundle [33090,34882] 33090 ⟨348,[25,77,0,25,0,25,117,77,77,83,65,102,83,43,77,145],61,302,[]⟩,
  .image [0,1,2,3,4,5,6,12,10,14,8,13,7,11,9,15] [33090,34882],
  .image [0,2,1,3,4,5,6,7,8,9,10,11,12,13,14,15] [33090,33858,34882,41026],
  .image [0,1,4,3,2,5,6,7,8,9,10,11,12,13,14,15] [33092,33860,34884,41028],
  .enter 33537,
  .pay ⟨1126,[276,0,0,114,0,114,358,276,276,292,169,201,307,63,216,540],228,898,[]⟩,
  .image [0,1,2,3,4,5,6,12,10,14,8,13,7,11,9,15] [33537],
  .enter 6464,
  .pay ⟨253,[0,0,0,0,0,0,82,53,65,77,29,65,65,48,53,113],58,195,[]⟩,
  .image [0,1,2,3,4,5,6,12,10,14,8,13,7,11,9,15] [6464],
  .pay ⟨605,[20,0,0,58,0,58,176,156,98,175,98,116,156,116,175,252],177,564,[34049]⟩,
  .image [1,0,2,3,4,5,6,7,8,9,10,11,12,13,14,15] [36993],
  .image [0,1,2,3,4,5,6,8,7,9,12,13,10,11,14,15] [36993,36994],
  .image [0,2,1,3,4,5,6,7,8,9,10,11,12,13,14,15] [34050,36994],
  .image [0,1,4,3,2,5,6,7,8,9,10,11,12,13,14,15] [34052,36996],
  .pay ⟨416,[0,0,0,63,0,63,137,79,79,121,79,84,79,84,121,168],111,368,[]⟩,
  .image [0,1,3,2,4,5,6,7,8,9,10,11,12,13,14,15] [32872],
  .image [0,1,2,3,5,4,6,7,8,9,10,11,12,13,14,15] [32868,32872],
  .image [0,2,1,3,4,5,6,7,8,9,10,11,12,13,14,15] [32852,32868],
  .image [0,1,2,4,3,5,6,7,8,9,10,11,12,13,14,15] [32850,32852,32872],
  .image [1,0,2,3,4,5,6,7,8,9,10,11,12,13,14,15] [32842,32850,32866],
  .image [0,1,3,2,4,5,6,7,8,9,10,11,12,13,14,15] [32841,32842],
  .image [0,2,1,3,4,5,6,7,8,9,10,11,12,13,14,15] [32837],
  .enter 9376,
  .pay ⟨30,[0,0,0,0,0,6,8,6,5,7,8,6,7,10,11,11],6,24,[]⟩,
  .image [0,1,2,3,5,4,6,7,8,9,10,11,12,13,14,15] [9376],
  .image [0,1,2,3,4,5,6,8,7,9,12,13,10,11,14,15] [9360,9376],
  .image [0,1,2,4,3,5,6,7,8,9,10,11,12,13,14,15] [6416,9360],
  .image [0,1,3,2,4,5,6,7,8,9,10,11,12,13,14,15] [6408,9352],
  .image [0,2,1,3,4,5,6,7,8,9,10,11,12,13,14,15] [6404,9348],
  .image [1,0,2,3,4,5,6,7,8,9,10,11,12,13,14,15] [6402,9346],
  .enter 16930,
  .enter 16916,
  .pay ⟨35,[0,6,6,0,6,6,8,7,7,13,7,6,7,6,13,12],3,32,[16905]⟩,
  .image [2,1,0,3,4,5,6,7,8,9,10,11,12,13,14,15] [16916],
  .image [0,1,2,4,3,5,6,7,8,9,10,11,12,13,14,15] [16913,16916],
  .image [0,1,3,2,4,5,6,7,8,9,10,11,12,13,14,15] [16905,16916],
  .bundle [10306,10336] 10306 ⟨32,[0,9,0,0,0,9,11,5,5,9,6,9,6,9,11,9],3,29,[]⟩,
  .pay ⟨125,[0,21,0,0,0,21,29,25,25,46,25,21,25,21,46,42],33,113,[]⟩,
  .image [1,0,2,3,4,5,6,7,8,9,10,11,12,13,14,15] [16930],
  .image [0,1,2,3,5,4,6,7,8,9,10,11,12,13,14,15] [16929,16930],
  .image [0,2,1,3,4,5,6,7,8,9,10,11,12,13,14,15] [16914,16930],
  .image [0,1,2,4,3,5,6,7,8,9,10,11,12,13,14,15] [16913,16914,16916],
  .image [0,1,3,2,4,5,6,7,8,9,10,11,12,13,14,15] [16905,16906,16916,16932],
  .image [0,2,1,3,4,5,6,7,8,9,10,11,12,13,14,15] [16901],
  .image [0,1,2,4,3,5,6,7,8,9,10,11,12,13,14,15] [16936],
  .enter 21024,
  .pay ⟨26,[0,0,0,0,0,11,4,4,7,11,4,4,11,3,11,7],4,22,[]⟩,
  .image [0,1,2,3,5,4,6,7,8,9,10,11,12,13,14,15] [21024],
  .image [0,1,2,3,4,5,6,8,7,9,12,13,10,11,14,15] [21008],
  .image [0,1,2,3,4,5,6,10,12,14,7,11,8,13,9,15] [17936,21008],
  .image [0,1,2,4,3,5,6,7,8,9,10,11,12,13,14,15] [17040,17168,17936,21008],
  .enter 18976,
  .pay ⟨340,[0,0,0,0,0,117,79,56,65,140,56,150,65,51,140,84],60,280,[]⟩,
  .image [0,1,2,3,5,4,6,7,8,9,10,11,12,13,14,15] [18976],
  .image [0,1,2,3,4,5,6,8,7,9,12,13,10,11,14,15] [18960,18976],
  .image [0,1,2,4,3,5,6,7,8,9,10,11,12,13,14,15] [18960,25104],
  .image [0,1,3,2,4,5,6,7,8,9,10,11,12,13,14,15] [18952,25096],
  .image [0,2,1,3,4,5,6,7,8,9,10,11,12,13,14,15] [18948,25092],
  .image [1,0,2,3,4,5,6,7,8,9,10,11,12,13,14,15] [18946,25090],
  .bundle [13440,11392,14464] 13440 ⟨115,[0,0,0,0,0,0,25,31,25,28,31,37,31,31,34,37],22,93,[]⟩,
  .image [0,1,2,3,4,5,6,8,7,9,12,13,10,11,14,15] [11392,13440,14464],
  .image [0,1,2,3,4,5,6,10,12,14,7,11,8,13,9,15] [7424,13440],
  .enter 10312,
  .enter 16976
]
noncomputable def out2 : List Frame := [⟨[16976,10312],[],[6528,9600,14592,7424,11520,13440,11392,14464,18945,25089,18946,25090,18948,25092,18952,25096,25104,25120,18960,18976,17032,17160,17928,21000,17040,17168,17936,21008,21024,16944,16899,16901,16902,16920,16936,16905,16906,16908,16916,16932,16913,16914,16929,16930,6401,9345,6402,9346,6404,9348,6408,9352,6416,6432,9360,9376,32835,32837,32838,32841,32849,32865,32842,32844,32880,32850,32866,32852,32856,32868,32872],[]⟩,⟨[10312],[],[6528,9600,14592,7424,11520,13440,11392,14464,18945,25089,18946,25090,18948,25092,18952,25096,25104,25120,18960,18976,17032,17160,17928,21000,17040,17168,17936,21008,21024,16944,16899,16901,16902,16920,16936,16905,16906,16908,16916,16932,16913,16914,16929,16930,6401,9345,6402,9346,6404,9348,6408,9352,6416,6432,9360,9376,32835,32837,32838,32841,32849,32865,32842,32844,32880,32850,32866,32852,32856,32868,32872],[16976]⟩,⟨[],[],[6528,9600,14592,7424,11520,13440,11392,14464,18945,25089,18946,25090,18948,25092,18952,25096,25104,25120,18960,18976,17032,17160,17928,21000,17040,17168,17936,21008,21024,16944,16899,16901,16902,16920,16936,16905,16906,16908,16916,16932,16913,16914,16929,16930,6401,9345,6402,9346,6404,9348,6408,9352,6416,6432,9360,9376,32835,32837,32838,32841,32849,32865,32842,32844,32880,32850,32866,32852,32856,32868,32872],[10312]⟩]
theorem check2 : run base page2 out1 = some out2 := by decide +kernel

noncomputable def page3 : List Op := [
  .pay ⟨65,[0,0,0,0,26,0,35,9,9,27,9,10,9,10,27,19],11,55,[]⟩,
  .image [0,1,4,3,2,5,6,7,8,9,10,11,12,13,14,15] [16976],
  .image [0,2,1,3,4,5,6,7,8,9,10,11,12,13,14,15] [16964],
  .image [1,0,2,3,4,5,6,7,8,9,10,11,12,13,14,15] [16962],
  .image [0,1,2,3,5,4,6,7,8,9,10,11,12,13,14,15] [16976],
  .bundle [33857,41025] 33857 ⟨136,[42,0,0,0,0,0,46,25,25,27,42,21,21,42,40,63],27,109,[]⟩,
  .image [0,1,2,3,4,5,6,8,7,9,12,13,10,11,14,15] [33857,41025],
  .image [1,0,2,3,4,5,6,7,8,9,10,11,12,13,14,15] [33857,34881,36929,41025],
  .image [0,1,2,3,4,5,6,10,12,14,7,11,8,13,9,15] [33857,33858,36929,36930],
  .image [0,2,1,3,4,5,6,7,8,9,10,11,12,13,14,15] [32962,33090,33858,34882,36930,41026],
  .image [0,1,4,3,2,5,6,7,8,9,10,11,12,13,14,15] [32964,33092,33860,34884,36932,41028],
  .image [0,1,2,3,5,4,6,7,8,9,10,11,12,13,14,15] [32976,33104,33872,34896,36944,41040],
  .enter 33928,
  .pay ⟨129,[0,0,0,40,0,0,39,40,20,30,40,20,20,20,30,61],29,110,[]⟩,
  .image [0,1,2,3,4,5,6,8,7,9,12,13,10,11,14,15] [33928],
  .enter 33864,
  .pay ⟨58,[0,0,0,23,0,0,23,11,9,10,23,12,4,14,15,25],10,49,[6464]⟩,
  .image [0,1,2,3,4,5,6,8,7,9,12,13,10,11,14,15] [33864],
  .image [0,1,2,3,4,5,6,10,12,14,7,11,8,13,9,15] [33864,36936],
  .bundle [10305,10306,10308,10320,10336] 10305 ⟨82,[0,0,0,0,0,0,28,13,13,24,15,24,15,24,28,24],30,76,[]⟩,
  .enter 41032,
  .pay ⟨75,[0,0,0,26,0,0,29,17,12,17,17,10,12,26,17,31],15,65,[6464]⟩,
  .image [0,1,2,3,4,5,6,8,7,9,12,13,10,11,14,15] [41032],
  .bundle [16968,49672] 49672 ⟨36,[0,0,0,10,0,0,16,5,5,10,5,10,5,10,10,14],6,30,[]⟩,
  .enter 11328,
  .pay ⟨633,[0,0,0,0,0,0,237,91,140,109,183,213,104,183,165,220],176,543,[6784]⟩,
  .image [0,1,2,3,4,5,6,8,7,9,12,13,10,11,14,15] [11328],
  .image [0,1,2,3,4,5,6,10,12,14,7,11,8,13,9,15] [11328,14400],
  .enter 6464,
  .pay ⟨117,[0,0,0,0,0,0,38,19,30,30,19,30,30,22,30,52],27,101,[9408]⟩,
  .image [0,1,2,3,4,5,6,8,7,9,12,13,10,11,14,15] [6464],
  .pay ⟨77,[0,0,0,0,0,0,18,17,17,25,17,16,17,16,25,32],27,74,[34056,37000]⟩,
  .image [0,1,3,2,4,5,6,7,8,9,10,11,12,13,14,15] [10312],
  .image [0,2,1,3,4,5,6,7,8,9,10,11,12,13,14,15] [10308],
  .image [1,0,2,3,4,5,6,7,8,9,10,11,12,13,14,15] [10306],
  .image [0,1,2,4,3,5,6,7,8,9,10,11,12,13,14,15] [10312],
  .image [0,1,2,3,5,4,6,7,8,9,10,11,12,13,14,15] [10320],
  .pay ⟨59,[0,0,0,0,0,0,14,12,12,17,14,12,14,12,21,24],21,50,[]⟩
]
noncomputable def out3 : List Frame := []
theorem check3 : run base page3 out2 = some out3 := by decide +kernel

noncomputable def pages : List (List Op) := [page0,page1,page2,page3]
theorem certified : Certified base pages :=
  ⟨by decide +kernel, .more check0 (.more check1 (.more check2 (.more check3 (.nil))))⟩
end Heavy.AllLow.R_115
namespace Heavy.AllLow.R_116
set_option maxHeartbeats 6000000
set_option maxRecDepth 16384
noncomputable def base : List Nat := [5696,16944,35456,41728,52224,61440]

noncomputable def page0 : List Op := [
  .pay ⟨490,[0,0,0,0,156,156,82,74,82,238,87,79,83,83,162,162],90,400,[]⟩
]
noncomputable def out0 : List Frame := []
theorem check0 : run base page0 [initial] = some out0 := by decide +kernel

noncomputable def pages : List (List Op) := [page0]
theorem certified : Certified base pages :=
  ⟨by decide +kernel, .more check0 (.nil)⟩
end Heavy.AllLow.R_116
namespace Heavy.AllLow.R_117
set_option maxHeartbeats 6000000
set_option maxRecDepth 16384
noncomputable def base : List Nat := [5696,16992,35456,41728,52224,61440]

noncomputable def page0 : List Op := [
  .pay ⟨31,[0,0,0,0,0,8,9,1,1,9,7,7,7,7,14,14],8,23,[]⟩
]
noncomputable def out0 : List Frame := []
theorem check0 : run base page0 [initial] = some out0 := by decide +kernel

noncomputable def pages : List (List Op) := [page0]
theorem certified : Certified base pages :=
  ⟨by decide +kernel, .more check0 (.nil)⟩
end Heavy.AllLow.R_117
namespace Heavy.AllLow.R_118
set_option maxHeartbeats 6000000
set_option maxRecDepth 16384
noncomputable def base : List Nat := [5696,22656,25344,35584,52224,61440]

noncomputable def page0 : List Op := [
  .pay ⟨151,[0,0,0,0,0,0,19,4,45,64,19,49,49,45,49,45],38,113,[]⟩
]
noncomputable def out0 : List Frame := []
theorem check0 : run base page0 [initial] = some out0 := by decide +kernel

noncomputable def pages : List (List Op) := [page0]
theorem certified : Certified base pages :=
  ⟨by decide +kernel, .more check0 (.nil)⟩
end Heavy.AllLow.R_118
namespace Heavy.AllLow.R_119
set_option maxHeartbeats 6000000
set_option maxRecDepth 16384
noncomputable def base : List Nat := [5696,24768,35456,49920,52224,61440]

noncomputable def page0 : List Op := [
  .pay ⟨65,[0,0,0,0,0,0,17,12,12,24,12,12,12,12,24,31],17,48,[]⟩
]
noncomputable def out0 : List Frame := []
theorem check0 : run base page0 [initial] = some out0 := by decide +kernel

noncomputable def pages : List (List Op) := [page0]
theorem certified : Certified base pages :=
  ⟨by decide +kernel, .more check0 (.nil)⟩
end Heavy.AllLow.R_119
namespace Heavy.AllLow.R_120
set_option maxHeartbeats 6000000
set_option maxRecDepth 16384
noncomputable def base : List Nat := [5696,25216,35584,41056,52224,61440]

noncomputable def page0 : List Op := [
  .pay ⟨83,[0,0,0,0,0,9,17,15,24,32,17,24,17,24,24,33],18,65,[]⟩
]
noncomputable def out0 : List Frame := []
theorem check0 : run base page0 [initial] = some out0 := by decide +kernel

noncomputable def pages : List (List Op) := [page0]
theorem certified : Certified base pages :=
  ⟨by decide +kernel, .more check0 (.nil)⟩
end Heavy.AllLow.R_120
namespace Heavy.AllLow.R_121
set_option maxHeartbeats 6000000
set_option maxRecDepth 16384
noncomputable def base : List Nat := [5696,25856,35584,41600,52224,61440]

noncomputable def page0 : List Op := [
  .pay ⟨142,[0,0,0,0,0,0,19,2,32,53,51,51,19,34,51,53],38,104,[]⟩
]
noncomputable def out0 : List Frame := []
theorem check0 : run base page0 [initial] = some out0 := by decide +kernel

noncomputable def pages : List (List Op) := [page0]
theorem certified : Certified base pages :=
  ⟨by decide +kernel, .more check0 (.nil)⟩
end Heavy.AllLow.R_121
namespace Heavy.AllLow.R_122
set_option maxHeartbeats 6000000
set_option maxRecDepth 16384
noncomputable def base : List Nat := [5696,26688,35584,41600,52224,61440]

noncomputable def page0 : List Op := [
  .pay ⟨34,[0,0,0,0,0,0,7,0,0,7,10,12,10,12,15,15],12,22,[]⟩
]
noncomputable def out0 : List Frame := []
theorem check0 : run base page0 [initial] = some out0 := by decide +kernel

noncomputable def pages : List (List Op) := [page0]
theorem certified : Certified base pages :=
  ⟨by decide +kernel, .more check0 (.nil)⟩
end Heavy.AllLow.R_122
namespace Heavy.AllLow.R_123
set_option maxHeartbeats 6000000
set_option maxRecDepth 16384
noncomputable def base : List Nat := [5696,32880,35456,41728,52224,61440]

noncomputable def page0 : List Op := [
  .enter 9376,
  .pay ⟨371,[0,0,0,0,27,84,92,57,27,92,122,114,65,84,114,168],81,290,[]⟩,
  .image [0,1,2,3,5,4,6,7,8,9,10,11,12,13,14,15] [9376],
  .image [0,1,2,3,4,5,6,8,7,9,12,13,10,11,14,15] [9360,9376],
  .enter 33798,
  .enter 32841,
  .pay ⟨389,[48,48,48,48,67,67,115,64,48,112,105,73,105,105,114,140],0,341,[]⟩,
  .enter 33289,
  .pay ⟨43,[6,6,6,6,8,8,10,6,6,14,11,9,8,12,9,17],0,37,[]⟩,
  .pay ⟨41,[0,3,3,0,6,6,9,3,3,9,12,9,11,11,14,20],9,32,[36873]⟩,
  .image [1,0,2,3,4,5,6,7,8,9,10,11,12,13,14,15] [33798],
  .image [0,1,3,2,4,5,6,7,8,9,10,11,12,13,14,15] [33797,33798],
  .image [0,1,2,3,4,5,6,8,7,9,12,13,10,11,14,15] [33797,33798,33801,33802],
  .image [0,2,1,3,4,5,6,7,8,9,10,11,12,13,14,15] [33797,33802,36869,36874],
  .enter 16913,
  .pay ⟨18,[2,0,0,0,4,2,4,1,3,6,4,3,4,5,6,8],4,14,[]⟩,
  .image [0,1,2,3,5,4,6,7,8,9,10,11,12,13,14,15] [16913],
  .image [1,0,2,3,4,5,6,7,8,9,10,11,12,13,14,15] [16913,16929],
  .image [0,2,1,3,4,5,6,7,8,9,10,11,12,13,14,15] [16914,16930],
  .image [0,1,3,2,4,5,6,7,8,9,10,11,12,13,14,15] [16916,16932],
  .enter 10305,
  .enter 32844,
  .pay ⟨43,[6,0,6,6,6,6,13,6,9,10,10,9,10,12,12,18],3,34,[]⟩,
  .image [0,2,1,3,4,5,6,7,8,9,10,11,12,13,14,15] [32844],
  .image [0,1,3,2,4,5,6,7,8,9,10,11,12,13,14,15] [32842],
  .enter 16968,
  .pay ⟨8,[1,0,0,2,1,1,3,1,1,3,1,2,1,2,2,3],1,7,[]⟩,
  .image [0,1,3,2,4,5,6,7,8,9,10,11,12,13,14,15] [16968],
  .image [0,2,1,3,4,5,6,7,8,9,10,11,12,13,14,15] [16964],
  .enter 10312,
  .enter 33289,
  .pay ⟨131,[23,0,0,23,13,13,59,7,7,37,23,46,23,46,16,46],19,112,[]⟩,
  .enter 32964,
  .pay ⟨1104,[151,151,161,151,184,184,345,207,197,253,253,302,253,302,197,391],7,946,[]⟩,
  .image [0,1,2,3,4,5,6,8,7,9,12,13,10,11,14,15] [32964],
  .image [0,2,1,3,4,5,6,7,8,9,10,11,12,13,14,15] [32964,33092],
  .enter 32835,
  .pay ⟨64,[12,12,0,6,8,8,22,9,9,14,14,15,14,15,18,26],6,52,[]⟩,
  .image [0,2,1,3,4,5,6,7,8,9,10,11,12,13,14,15] [32835],
  .pay ⟨164,[12,0,0,12,24,24,50,15,21,38,38,45,38,51,42,66],36,140,[16832]⟩,
  .image [0,1,3,2,4,5,6,7,8,9,10,11,12,13,14,15] [10312],
  .image [0,2,1,3,4,5,6,7,8,9,10,11,12,13,14,15] [10308],
  .enter 32835,
  .pay ⟨166,[30,30,0,0,18,18,58,15,15,40,34,39,34,39,48,72],30,142,[16832]⟩,
  .image [0,2,1,3,4,5,6,7,8,9,10,11,12,13,14,15] [32835],
  .image [0,1,3,2,4,5,6,7,8,9,10,11,12,13,14,15] [32837],
  .pay ⟨145,[0,0,0,0,20,20,33,13,20,46,33,33,33,40,40,73],39,119,[16832]⟩,
  .image [1,0,2,3,4,5,6,7,8,9,10,11,12,13,14,15] [10305],
  .image [0,2,1,3,4,5,6,7,8,9,10,11,12,13,14,15] [10306],
  .image [0,1,3,2,4,5,6,7,8,9,10,11,12,13,14,15] [10308],
  .enter 32837,
  .pay ⟨290,[33,0,33,0,33,33,86,33,33,86,59,72,59,72,78,138],60,230,[32842,33290]⟩,
  .image [1,0,2,3,4,5,6,7,8,9,10,11,12,13,14,15] [32837],
  .image [0,1,3,2,4,5,6,7,8,9,10,11,12,13,14,15] [32837,32838],
  .image [0,2,1,3,4,5,6,7,8,9,10,11,12,13,14,15] [32837,32842],
  .pay ⟨358,[0,0,0,0,49,49,82,33,48,114,81,81,81,96,96,178],99,292,[16832]⟩
]
noncomputable def out0 : List Frame := []
theorem check0 : run base page0 [initial] = some out0 := by decide +kernel

noncomputable def pages : List (List Op) := [page0]
theorem certified : Certified base pages :=
  ⟨by decide +kernel, .more check0 (.nil)⟩
end Heavy.AllLow.R_123
namespace Heavy.AllLow.R_124
set_option maxHeartbeats 6000000
set_option maxRecDepth 16384
noncomputable def base : List Nat := [5696,32880,37248,43520,52224,61440]

noncomputable def page0 : List Op := [
  .pay ⟨304,[0,0,0,0,69,69,70,24,24,70,70,69,94,69,69,162],72,232,[]⟩
]
noncomputable def out0 : List Frame := []
theorem check0 : run base page0 [initial] = some out0 := by decide +kernel

noncomputable def pages : List (List Op) := [page0]
theorem certified : Certified base pages :=
  ⟨by decide +kernel, .more check0 (.nil)⟩
end Heavy.AllLow.R_124
namespace Heavy.AllLow.R_125
set_option maxHeartbeats 6000000
set_option maxRecDepth 16384
noncomputable def base : List Nat := [5696,33120,37248,43520,52224,61440]

noncomputable def page0 : List Op := [
  .pay ⟨4,[0,0,0,0,0,1,1,0,1,1,1,1,1,1,1,2],1,3,[]⟩
]
noncomputable def out0 : List Frame := []
theorem check0 : run base page0 [initial] = some out0 := by decide +kernel

noncomputable def pages : List (List Op) := [page0]
theorem certified : Certified base pages :=
  ⟨by decide +kernel, .more check0 (.nil)⟩
end Heavy.AllLow.R_125
namespace Heavy.AllLow.R_126
set_option maxHeartbeats 6000000
set_option maxRecDepth 16384
noncomputable def base : List Nat := [5696,35456,41056,49920,52224,61440]

noncomputable def page0 : List Op := [
  .pay ⟨140,[0,0,0,0,0,6,35,6,27,35,35,33,35,33,60,66],39,101,[]⟩
]
noncomputable def out0 : List Frame := []
theorem check0 : run base page0 [initial] = some out0 := by decide +kernel

noncomputable def pages : List (List Op) := [page0]
theorem certified : Certified base pages :=
  ⟨by decide +kernel, .more check0 (.nil)⟩
end Heavy.AllLow.R_126
namespace Heavy.AllLow.R_127
set_option maxHeartbeats 6000000
set_option maxRecDepth 16384
noncomputable def base : List Nat := [5696,35584,41600,49248,52224,61440]

noncomputable def page0 : List Op := [
  .pay ⟨178,[0,0,0,0,0,39,43,3,3,49,43,42,43,42,78,84],51,127,[]⟩
]
noncomputable def out0 : List Frame := []
theorem check0 : run base page0 [initial] = some out0 := by decide +kernel

noncomputable def pages : List (List Op) := [page0]
theorem certified : Certified base pages :=
  ⟨by decide +kernel, .more check0 (.nil)⟩
end Heavy.AllLow.R_127
namespace Heavy.AllLow.R_128
set_option maxHeartbeats 6000000
set_option maxRecDepth 16384
noncomputable def base : List Nat := [5760,5888,6240,43520,52224,61440]

noncomputable def page0 : List Op := [
  .pay ⟨69,[0,0,0,0,0,20,20,7,7,14,14,20,34,20,20,20],15,54,[]⟩
]
noncomputable def out0 : List Frame := []
theorem check0 : run base page0 [initial] = some out0 := by decide +kernel

noncomputable def pages : List (List Op) := [page0]
theorem certified : Certified base pages :=
  ⟨by decide +kernel, .more check0 (.nil)⟩
end Heavy.AllLow.R_128
namespace Heavy.AllLow.R_129
set_option maxHeartbeats 6000000
set_option maxRecDepth 16384
noncomputable def base : List Nat := [5760,5888,33216,43520,52224,61440]

noncomputable def page0 : List Op := [
  .pay ⟨82,[0,0,0,0,0,0,17,17,17,31,31,14,31,14,14,31],20,62,[]⟩
]
noncomputable def out0 : List Frame := []
theorem check0 : run base page0 [initial] = some out0 := by decide +kernel

noncomputable def pages : List (List Op) := [page0]
theorem certified : Certified base pages :=
  ⟨by decide +kernel, .more check0 (.nil)⟩
end Heavy.AllLow.R_129
namespace Heavy.AllLow.R_130
set_option maxHeartbeats 6000000
set_option maxRecDepth 16384
noncomputable def base : List Nat := [5760,6192,10432,11008,52224,61440]

noncomputable def page0 : List Op := [
  .pay ⟨187,[0,0,0,0,60,60,19,35,19,35,41,79,76,54,41,41],32,155,[]⟩
]
noncomputable def out0 : List Frame := []
theorem check0 : run base page0 [initial] = some out0 := by decide +kernel

noncomputable def pages : List (List Op) := [page0]
theorem certified : Certified base pages :=
  ⟨by decide +kernel, .more check0 (.nil)⟩
end Heavy.AllLow.R_130
namespace Heavy.AllLow.R_131
set_option maxHeartbeats 6000000
set_option maxRecDepth 16384
noncomputable def base : List Nat := [5760,6240,9296,11008,52224,61440]

noncomputable def page0 : List Op := [
  .pay ⟨6,[0,0,0,0,1,1,2,1,1,2,2,2,2,2,1,1],1,5,[]⟩
]
noncomputable def out0 : List Frame := []
theorem check0 : run base page0 [initial] = some out0 := by decide +kernel

noncomputable def pages : List (List Op) := [page0]
theorem certified : Certified base pages :=
  ⟨by decide +kernel, .more check0 (.nil)⟩
end Heavy.AllLow.R_131
namespace Heavy.AllLow.R_132
set_option maxHeartbeats 6000000
set_option maxRecDepth 16384
noncomputable def base : List Nat := [5760,6240,11008,33216,52224,61440]

noncomputable def page0 : List Op := [
  .pay ⟨31,[0,0,0,0,0,4,7,5,7,9,9,11,9,9,9,12],6,25,[]⟩
]
noncomputable def out0 : List Frame := []
theorem check0 : run base page0 [initial] = some out0 := by decide +kernel

noncomputable def pages : List (List Op) := [page0]
theorem certified : Certified base pages :=
  ⟨by decide +kernel, .more check0 (.nil)⟩
end Heavy.AllLow.R_132
namespace Heavy.AllLow.R_133
set_option maxHeartbeats 6000000
set_option maxRecDepth 16384
noncomputable def base : List Nat := [5760,6240,11008,33360,52224,61440]

noncomputable def page0 : List Op := [
  .enter 16936,
  .pay ⟨85,[0,0,0,11,11,23,23,11,17,28,23,29,23,17,23,23],11,74,[]⟩,
  .image [0,1,3,2,4,5,6,7,8,9,10,11,12,13,14,15] [16936],
  .image [0,2,1,3,4,5,6,7,8,9,10,11,12,13,14,15] [16932],
  .image [1,0,2,3,4,5,6,7,8,9,10,11,12,13,14,15] [16930],
  .enter 33184,
  .pay ⟨90,[0,0,0,0,11,25,15,21,21,32,21,25,25,21,21,32],12,78,[]⟩,
  .enter 9281,
  .pay ⟨62,[9,0,0,0,9,9,18,9,9,18,18,18,18,18,18,18],8,54,[]⟩,
  .image [1,0,2,3,4,5,6,7,8,9,10,11,12,13,14,15] [9281],
  .image [0,2,1,3,4,5,6,7,8,9,10,11,12,13,14,15] [9282],
  .image [0,1,3,2,4,5,6,7,8,9,10,11,12,13,14,15] [9284],
  .enter 5392,
  .pay ⟨332,[0,0,0,0,61,66,92,48,61,74,83,92,127,105,79,105],52,280,[]⟩,
  .image [0,1,2,3,4,5,6,8,7,9,13,12,11,10,14,15] [5392],
  .enter 6164,
  .pay ⟨425,[0,0,72,0,74,72,74,57,57,116,108,144,144,108,102,161],63,362,[]⟩,
  .image [0,2,1,3,4,5,6,7,8,9,10,11,12,13,14,15] [6164],
  .image [1,0,2,3,4,5,6,7,8,9,10,11,12,13,14,15] [6162],
  .image [0,1,3,2,4,5,6,7,8,9,10,11,12,13,14,15] [6164],
  .enter 34948,
  .pay ⟨356,[0,0,30,0,30,84,114,53,45,98,68,129,137,84,84,114],60,296,[]⟩,
  .image [0,2,1,3,4,5,6,7,8,9,10,11,12,13,14,15] [34948],
  .image [0,1,2,3,4,5,6,8,7,9,13,12,11,10,14,15] [34946,34948],
  .image [1,0,2,3,4,5,6,7,8,9,10,11,12,13,14,15] [34946,37122],
  .image [0,1,3,2,4,5,6,7,8,9,10,11,12,13,14,15] [34948,37124],
  .enter 18576,
  .pay ⟨65,[0,0,0,0,15,15,15,15,8,23,15,23,18,11,18,18],9,56,[]⟩,
  .image [0,1,2,3,4,5,6,8,7,9,13,12,11,10,14,15] [18576],
  .enter 16961,
  .pay ⟨60,[2,0,0,0,4,14,20,7,7,18,14,21,21,14,16,18],12,50,[]⟩,
  .image [1,0,2,3,4,5,6,7,8,9,10,11,12,13,14,15] [16961],
  .image [0,2,1,3,4,5,6,7,8,9,10,11,12,13,14,15] [16962],
  .image [0,1,3,2,4,5,6,7,8,9,10,11,12,13,14,15] [16964],
  .enter 33313,
  .pay ⟨302,[29,0,0,0,29,59,59,34,34,97,78,93,93,78,88,117],58,268,[9264,33216]⟩,
  .image [1,0,2,3,4,5,6,7,8,9,10,11,12,13,14,15] [33313],
  .image [0,2,1,3,4,5,6,7,8,9,10,11,12,13,14,15] [33314],
  .image [0,1,3,2,4,5,6,7,8,9,10,11,12,13,14,15] [33316],
  .pay ⟨98,[0,0,0,0,8,24,30,11,11,28,24,35,35,24,26,32],20,86,[9264,16832,33216]⟩
]
noncomputable def out0 : List Frame := []
theorem check0 : run base page0 [initial] = some out0 := by decide +kernel

noncomputable def pages : List (List Op) := [page0]
theorem certified : Certified base pages :=
  ⟨by decide +kernel, .more check0 (.nil)⟩
end Heavy.AllLow.R_133
namespace Heavy.AllLow.R_134
set_option maxHeartbeats 6000000
set_option maxRecDepth 16384
noncomputable def base : List Nat := [5760,6240,13568,43520,52224,61440]

noncomputable def page0 : List Op := [
  .pay ⟨172,[0,0,0,0,0,21,21,14,37,35,51,58,72,58,37,58],42,130,[]⟩
]
noncomputable def out0 : List Frame := []
theorem check0 : run base page0 [initial] = some out0 := by decide +kernel

noncomputable def pages : List (List Op) := [page0]
theorem certified : Certified base pages :=
  ⟨by decide +kernel, .more check0 (.nil)⟩
end Heavy.AllLow.R_134
namespace Heavy.AllLow.R_135
set_option maxHeartbeats 6000000
set_option maxRecDepth 16384
noncomputable def base : List Nat := [5760,6464,10880,49920,52224,61440]

noncomputable def page0 : List Op := [
  .pay ⟨18,[0,0,0,0,0,0,5,5,5,5,5,5,5,5,5,5],3,15,[]⟩
]
noncomputable def out0 : List Frame := []
theorem check0 : run base page0 [initial] = some out0 := by decide +kernel

noncomputable def pages : List (List Op) := [page0]
theorem certified : Certified base pages :=
  ⟨by decide +kernel, .more check0 (.nil)⟩
end Heavy.AllLow.R_135
namespace Heavy.AllLow.R_136
set_option maxHeartbeats 6000000
set_option maxRecDepth 16384
noncomputable def base : List Nat := [5760,6720,10880,49920,52224,61440]

noncomputable def page0 : List Op := [
  .pay ⟨13,[0,0,0,0,0,0,4,2,2,6,2,4,4,2,4,4],3,10,[]⟩
]
noncomputable def out0 : List Frame := []
theorem check0 : run base page0 [initial] = some out0 := by decide +kernel

noncomputable def pages : List (List Op) := [page0]
theorem certified : Certified base pages :=
  ⟨by decide +kernel, .more check0 (.nil)⟩
end Heavy.AllLow.R_136
namespace Heavy.AllLow.R_137
set_option maxHeartbeats 6000000
set_option maxRecDepth 16384
noncomputable def base : List Nat := [5760,9504,35584,41152,52224,61440]

noncomputable def page0 : List Op := [
  .pay ⟨43,[0,0,0,0,0,8,3,11,8,8,16,15,8,11,15,18],9,34,[]⟩
]
noncomputable def out0 : List Frame := []
theorem check0 : run base page0 [initial] = some out0 := by decide +kernel

noncomputable def pages : List (List Op) := [page0]
theorem certified : Certified base pages :=
  ⟨by decide +kernel, .more check0 (.nil)⟩
end Heavy.AllLow.R_137
namespace Heavy.AllLow.R_138
set_option maxHeartbeats 6000000
set_option maxRecDepth 16384
noncomputable def base : List Nat := [5760,9536,22784,43520,52224,61440]

noncomputable def page0 : List Op := [
  .pay ⟨18,[0,0,0,0,0,0,5,5,5,5,5,5,5,5,5,5],3,15,[]⟩
]
noncomputable def out0 : List Frame := []
theorem check0 : run base page0 [initial] = some out0 := by decide +kernel

noncomputable def pages : List (List Op) := [page0]
theorem certified : Certified base pages :=
  ⟨by decide +kernel, .more check0 (.nil)⟩
end Heavy.AllLow.R_138
namespace Heavy.AllLow.R_139
set_option maxHeartbeats 6000000
set_option maxRecDepth 16384
noncomputable def base : List Nat := [5760,9536,24960,43520,52224,61440]

noncomputable def page0 : List Op := [
  .pay ⟨5,[0,0,0,0,0,0,2,1,2,1,2,1,1,2,1,1],1,4,[]⟩
]
noncomputable def out0 : List Frame := []
theorem check0 : run base page0 [initial] = some out0 := by decide +kernel

noncomputable def pages : List (List Op) := [page0]
theorem certified : Certified base pages :=
  ⟨by decide +kernel, .more check0 (.nil)⟩
end Heavy.AllLow.R_139
namespace Heavy.AllLow.R_140
set_option maxHeartbeats 6000000
set_option maxRecDepth 16384
noncomputable def base : List Nat := [5760,9536,39168,43520,52224,61440]

noncomputable def page0 : List Op := [
  .pay ⟨65,[0,0,0,0,0,0,13,13,13,13,26,24,13,13,24,24],15,50,[]⟩
]
noncomputable def out0 : List Frame := []
theorem check0 : run base page0 [initial] = some out0 := by decide +kernel

noncomputable def pages : List (List Op) := [page0]
theorem certified : Certified base pages :=
  ⟨by decide +kernel, .more check0 (.nil)⟩
end Heavy.AllLow.R_140
namespace Heavy.AllLow.R_141
set_option maxHeartbeats 6000000
set_option maxRecDepth 16384
noncomputable def base : List Nat := [5760,10432,11008,33184,52224,61440]

noncomputable def page0 : List Op := [
  .pay ⟨99,[0,0,0,0,0,32,15,32,32,33,17,32,17,32,17,33],18,81,[]⟩
]
noncomputable def out0 : List Frame := []
theorem check0 : run base page0 [initial] = some out0 := by decide +kernel

noncomputable def pages : List (List Op) := [page0]
theorem certified : Certified base pages :=
  ⟨by decide +kernel, .more check0 (.nil)⟩
end Heavy.AllLow.R_141
namespace Heavy.AllLow.R_142
set_option maxHeartbeats 6000000
set_option maxRecDepth 16384
noncomputable def base : List Nat := [5760,10432,14592,51712,52224,61440]

noncomputable def page0 : List Op := [
  .pay ⟨135,[0,0,0,0,0,0,6,29,37,23,23,43,60,57,37,37],32,103,[]⟩
]
noncomputable def out0 : List Frame := []
theorem check0 : run base page0 [initial] = some out0 := by decide +kernel

noncomputable def pages : List (List Op) := [page0]
theorem certified : Certified base pages :=
  ⟨by decide +kernel, .more check0 (.nil)⟩
end Heavy.AllLow.R_142
namespace Heavy.AllLow.R_143
set_option maxHeartbeats 6000000
set_option maxRecDepth 16384
noncomputable def base : List Nat := [5760,10880,32992,49920,52224,61440]

noncomputable def page0 : List Op := [
  .pay ⟨52,[0,0,0,0,0,4,4,22,18,18,9,9,9,9,18,22],12,40,[]⟩
]
noncomputable def out0 : List Frame := []
theorem check0 : run base page0 [initial] = some out0 := by decide +kernel

noncomputable def pages : List (List Op) := [page0]
theorem certified : Certified base pages :=
  ⟨by decide +kernel, .more check0 (.nil)⟩
end Heavy.AllLow.R_143
