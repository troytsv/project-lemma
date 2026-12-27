import CFanPath
set_option maxRecDepth 500000
set_option maxHeartbeats 0
namespace Current.Fan
def pool0 : Pool
  | .full => [49]
  | .x => []
  | .wx => []
  | .w => []
  | .pick => [41, 46, 48]
  | .e0 => []
  | .e1 => []
  | .e => []
  | .r => [37]
  | .done => [30, 36]
def pool1 : Pool
  | .full => [114]
  | .x => [0]
  | .wx => []
  | .w => []
  | .pick => [95, 108, 112, 113]
  | .e0 => []
  | .e1 => []
  | .e => []
  | .r => [43]
  | .done => [44, 81]
def pool2 : Pool
  | .full => [220]
  | .x => [0, 95]
  | .wx => [200]
  | .w => []
  | .pick => [181, 216, 218, 219]
  | .e0 => [96]
  | .e1 => []
  | .e => []
  | .r => [58]
  | .done => [57, 141]
def pool3 : Pool
  | .full => [286]
  | .x => [0, 111]
  | .wx => []
  | .w => [98]
  | .pick => [226, 280, 281, 284, 285]
  | .e0 => []
  | .e1 => [98]
  | .e => []
  | .r => [45]
  | .done => [46, 137]
def pool4 : Pool
  | .full => [418]
  | .x => [0, 102]
  | .wx => [248]
  | .w => [103]
  | .pick => [330, 377, 378, 409, 411, 416]
  | .e0 => [117]
  | .e1 => []
  | .e => [103]
  | .r => [51]
  | .done => [50, 161]
def pool5 : Pool
  | .full => [389]
  | .x => [0, 104]
  | .wx => []
  | .w => [98]
  | .pick => [329, 380, 385, 414, 420]
  | .e0 => []
  | .e1 => [98]
  | .e => [98]
  | .r => [45]
  | .done => [46, 159]
def pool6 : Pool
  | .full => [503]
  | .x => [0, 102]
  | .wx => [301]
  | .w => [103]
  | .pick => [437, 490, 496, 502, 536, 545]
  | .e0 => [117]
  | .e1 => []
  | .e => [103]
  | .r => [51]
  | .done => [50, 177]
def pool7 : Pool
  | .full => [426]
  | .x => [0, 104]
  | .wx => []
  | .w => [98]
  | .pick => [361, 416, 419, 454, 463]
  | .e0 => []
  | .e1 => [98]
  | .e => [98]
  | .r => [45]
  | .done => [46, 169]
def pool8 : Pool
  | .full => [527]
  | .x => [0, 102]
  | .wx => [295]
  | .w => [103]
  | .pick => [460, 513, 518, 526, 560, 572]
  | .e0 => [117]
  | .e1 => []
  | .e => [103]
  | .r => [51]
  | .done => [50, 180]
def pool9 : Pool
  | .full => [434]
  | .x => [0, 104]
  | .wx => []
  | .w => [98]
  | .pick => [369, 424, 427, 462, 472]
  | .e0 => []
  | .e1 => [98]
  | .e => [98]
  | .r => [45]
  | .done => [46, 170]
def pool10 : Pool
  | .full => [529]
  | .x => [0, 102]
  | .wx => [295]
  | .w => [103]
  | .pick => [462, 515, 520, 528, 561, 574]
  | .e0 => [117]
  | .e1 => []
  | .e => [103]
  | .r => [51]
  | .done => [50, 180]
def pool11 : Pool
  | .full => [434]
  | .x => [0, 104]
  | .wx => []
  | .w => [98]
  | .pick => [369, 424, 427, 462, 472]
  | .e0 => []
  | .e1 => [98]
  | .e => [98]
  | .r => [45]
  | .done => [46, 170]
theorem initialPath : startAt pool0 := checkedStart (by decide +kernel)
theorem advance0 : StepAt pool0 pool1 id ⟨A9,A10,A11,A12,A13⟩ true false :=
  checkedStep (by decide +kernel)
theorem advance1 : StepAt pool1 pool2 id ⟨A14,A15,A16,A17,A18⟩ false true :=
  checkedStep (by decide +kernel)
theorem advance2 : StepAt pool2 pool3 id ⟨A19,A20,A21,A22,A23⟩ false false :=
  checkedStep (by decide +kernel)
theorem advance3 : StepAt pool3 pool4 id ⟨A24,A25,A26,A27,A28⟩ false true :=
  checkedStep (by decide +kernel)
theorem exit4 : StopAt pool4 A29 := checkedStop (by decide +kernel)
theorem advance4 : StepAt pool4 pool5 (fun v=>hop A29 true v) ⟨A30,A31,A32,A33,A34⟩ false false :=
  checkedStep (by decide +kernel)
theorem advance5 : StepAt pool5 pool6 id ⟨A35,A36,A37,A38,A39⟩ false true :=
  checkedStep (by decide +kernel)
theorem exit6 : StopAt pool6 A40 := checkedStop (by decide +kernel)
theorem advance6 : StepAt pool6 pool7 (fun v=>hop A40 true v) ⟨A41,A42,A43,A44,A45⟩ false false :=
  checkedStep (by decide +kernel)
theorem advance7 : StepAt pool7 pool8 id ⟨A46,A47,A48,A49,A50⟩ false true :=
  checkedStep (by decide +kernel)
theorem exit8 : StopAt pool8 A51 := checkedStop (by decide +kernel)
theorem advance8 : StepAt pool8 pool9 (fun v=>hop A51 true v) ⟨A52,A53,A54,A55,A56⟩ false false :=
  checkedStep (by decide +kernel)
theorem advance9 : StepAt pool9 pool10 id ⟨A57,A58,A59,A60,A61⟩ false true :=
  checkedStep (by decide +kernel)
theorem exit10 : StopAt pool10 A62 := checkedStop (by decide +kernel)
theorem advance10 : StepAt pool10 pool11 (fun v=>hop A62 true v) ⟨A63,A64,A65,A66,A67⟩ false false :=
  checkedStep (by decide +kernel)
theorem advance11 : StepAt pool11 pool10 id ⟨A68,A69,A70,A71,A72⟩ false true :=
  checkedStep (by decide +kernel)
#print axioms advance11
end Current.Fan
