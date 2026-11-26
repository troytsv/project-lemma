import GradedNumeric

namespace CoverForty.SevenInit4
open Incidence BranchPrice GradedPrice
set_option maxRecDepth 100000
set_option maxHeartbeats 0
def core : Fin 7 → ℕ := ![99,172,340,658,1290,1541,2073]
private def axes : List ℕ := [99,172,340,658,1290,1541,2073]
private theorem seeds : List.ofFn core = axes := by decide +kernel
private def hit (m : Nat) := axes.all (fun t => (m &&& t) != 0)

private def coords0 : List Block := [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14]
private def lows0 : List ℕ := [15,23,39,71,135,263,519,1031,2055,4103,8199,16391,27,75,267,51,147,99,291,195,387,29,141,525,277,1045,389,1157,773,1541,57,89,153,281,537,1049,2073,4121,8217,16409,201,585,393,777,305,1073,401,1169,417,801,449,1217,897,1409,2433,4481,8577,16769]
private def coords1 : List Block := [1,2,3,4,5,6,7,8,9,10,11,12,13,14]
private def lows1 : List ℕ := [30,46,78,142,270,526,1038,2062,4110,8206,16398,54,86,150,278,534,1046,2070,4118,8214,16406,2086,2118,2182,2310,2566,3078,6150,10246,18438,538,1050,586,1098,778,1290,562,1074,658,1170]
private def coords2 : List Block := [2,3,4,5,6,7,8,9,10,11,12,13,14]
private def lows2 : List ℕ := [60,92,172,556,204,588,308,1076,340,1108]
private def coords3 : List Block := [3,4,5,6,7,8,9,10,11,12,13,14]
private def lows3 : List ℕ := [568,1080,600,1112,616,808,712,1224,840,1608,2632,4680,8776,16968]
private def coords4 : List Block := [4,5,6,7,8,9,10,11,12,13,14]
private def lows4 : List ℕ := [1136,1200,816,1328,1584,3120,5168,9264,17456,1232]
private def coords5 : List Block := [5,6,7,8,9,10,11,12,13,14]
private def lows5 : List ℕ := [2848]
private def coords6 : List Block := [6,7,8,9,10,11,12,13,14]
private def lows6 : List ℕ := [3264]
private def coords7 : List Block := [7,8,9,10,11,12,13,14]
private def lows7 : List ℕ := []
private def coords8 : List Block := [8,9,10,11,12,13,14]
private def lows8 : List ℕ := []
private def coords9 : List Block := [9,10,11,12,13,14]
private def lows9 : List ℕ := []
private def coords10 : List Block := [10,11,12,13,14]
private def lows10 : List ℕ := []
private def coords11 : List Block := [11,12,13,14]
private def lows11 : List ℕ := []
private def coords12 : List Block := [12,13,14]
private def lows12 : List ℕ := []
private def coords13 : List Block := [13,14]
private def lows13 : List ℕ := []
private def coords14 : List Block := [14]
private def lows14 : List ℕ := []
private def coords15 : List Block := []
private theorem range_eq : List.finRange 15 = coords0 := by decide +kernel
private theorem lowEnd : (chooseMasks coords15 4).filter hit = [] := by rfl
private theorem lowStep14 :
    ((chooseMasks coords15 3).map (fun m => m ||| 2^14)).filter hit = lows14 := by decide +kernel
private theorem lowTail14 :
    (chooseMasks coords14 4).filter hit = [] := by
  change (((chooseMasks coords15 3).map (fun m => m ||| 2^14)) ++ chooseMasks coords15 4).filter hit = _
  rw [List.filter_append,lowStep14,lowEnd]
  rfl
private theorem lowStep13 :
    ((chooseMasks coords14 3).map (fun m => m ||| 2^13)).filter hit = lows13 := by decide +kernel
private theorem lowTail13 :
    (chooseMasks coords13 4).filter hit = [] := by
  change (((chooseMasks coords14 3).map (fun m => m ||| 2^13)) ++ chooseMasks coords14 4).filter hit = _
  rw [List.filter_append,lowStep13,lowTail14]
  rfl
private theorem lowStep12 :
    ((chooseMasks coords13 3).map (fun m => m ||| 2^12)).filter hit = lows12 := by decide +kernel
private theorem lowTail12 :
    (chooseMasks coords12 4).filter hit = [] := by
  change (((chooseMasks coords13 3).map (fun m => m ||| 2^12)) ++ chooseMasks coords13 4).filter hit = _
  rw [List.filter_append,lowStep12,lowTail13]
  rfl
private theorem lowStep11 :
    ((chooseMasks coords12 3).map (fun m => m ||| 2^11)).filter hit = lows11 := by decide +kernel
private theorem lowTail11 :
    (chooseMasks coords11 4).filter hit = [] := by
  change (((chooseMasks coords12 3).map (fun m => m ||| 2^11)) ++ chooseMasks coords12 4).filter hit = _
  rw [List.filter_append,lowStep11,lowTail12]
  rfl
private theorem lowStep10 :
    ((chooseMasks coords11 3).map (fun m => m ||| 2^10)).filter hit = lows10 := by decide +kernel
private theorem lowTail10 :
    (chooseMasks coords10 4).filter hit = [] := by
  change (((chooseMasks coords11 3).map (fun m => m ||| 2^10)) ++ chooseMasks coords11 4).filter hit = _
  rw [List.filter_append,lowStep10,lowTail11]
  rfl
private theorem lowStep9 :
    ((chooseMasks coords10 3).map (fun m => m ||| 2^9)).filter hit = lows9 := by decide +kernel
private theorem lowTail9 :
    (chooseMasks coords9 4).filter hit = [] := by
  change (((chooseMasks coords10 3).map (fun m => m ||| 2^9)) ++ chooseMasks coords10 4).filter hit = _
  rw [List.filter_append,lowStep9,lowTail10]
  rfl
private theorem lowStep8 :
    ((chooseMasks coords9 3).map (fun m => m ||| 2^8)).filter hit = lows8 := by decide +kernel
private theorem lowTail8 :
    (chooseMasks coords8 4).filter hit = [] := by
  change (((chooseMasks coords9 3).map (fun m => m ||| 2^8)) ++ chooseMasks coords9 4).filter hit = _
  rw [List.filter_append,lowStep8,lowTail9]
  rfl
private theorem lowStep7 :
    ((chooseMasks coords8 3).map (fun m => m ||| 2^7)).filter hit = lows7 := by decide +kernel
private theorem lowTail7 :
    (chooseMasks coords7 4).filter hit = [] := by
  change (((chooseMasks coords8 3).map (fun m => m ||| 2^7)) ++ chooseMasks coords8 4).filter hit = _
  rw [List.filter_append,lowStep7,lowTail8]
  rfl
private theorem lowStep6 :
    ((chooseMasks coords7 3).map (fun m => m ||| 2^6)).filter hit = lows6 := by decide +kernel
private theorem lowTail6 :
    (chooseMasks coords6 4).filter hit = [3264] := by
  change (((chooseMasks coords7 3).map (fun m => m ||| 2^6)) ++ chooseMasks coords7 4).filter hit = _
  rw [List.filter_append,lowStep6,lowTail7]
  rfl
private theorem lowStep5 :
    ((chooseMasks coords6 3).map (fun m => m ||| 2^5)).filter hit = lows5 := by decide +kernel
private theorem lowTail5 :
    (chooseMasks coords5 4).filter hit = [2848,3264] := by
  change (((chooseMasks coords6 3).map (fun m => m ||| 2^5)) ++ chooseMasks coords6 4).filter hit = _
  rw [List.filter_append,lowStep5,lowTail6]
  rfl
private theorem lowStep4 :
    ((chooseMasks coords5 3).map (fun m => m ||| 2^4)).filter hit = lows4 := by decide +kernel
private theorem lowTail4 :
    (chooseMasks coords4 4).filter hit = [1136,1200,816,1328,1584,3120,5168,9264,17456,1232,2848,3264] := by
  change (((chooseMasks coords5 3).map (fun m => m ||| 2^4)) ++ chooseMasks coords5 4).filter hit = _
  rw [List.filter_append,lowStep4,lowTail5]
  rfl
private theorem lowStep3 :
    ((chooseMasks coords4 3).map (fun m => m ||| 2^3)).filter hit = lows3 := by decide +kernel
private theorem lowTail3 :
    (chooseMasks coords3 4).filter hit = [568,1080,600,1112,616,808,712,1224,840,1608,2632,4680,8776,16968,1136,1200,816,1328,1584,3120,5168,9264,17456,1232,2848,3264] := by
  change (((chooseMasks coords4 3).map (fun m => m ||| 2^3)) ++ chooseMasks coords4 4).filter hit = _
  rw [List.filter_append,lowStep3,lowTail4]
  rfl
private theorem lowStep2 :
    ((chooseMasks coords3 3).map (fun m => m ||| 2^2)).filter hit = lows2 := by decide +kernel
private theorem lowTail2 :
    (chooseMasks coords2 4).filter hit = [60,92,172,556,204,588,308,1076,340,1108,568,1080,600,1112,616,808,712,1224,840,1608,2632,4680,8776,16968,1136,1200,816,1328,1584,3120,5168,9264,17456,1232,2848,3264] := by
  change (((chooseMasks coords3 3).map (fun m => m ||| 2^2)) ++ chooseMasks coords3 4).filter hit = _
  rw [List.filter_append,lowStep2,lowTail3]
  rfl
private theorem lowStep1 :
    ((chooseMasks coords2 3).map (fun m => m ||| 2^1)).filter hit = lows1 := by decide +kernel
private theorem lowTail1 :
    (chooseMasks coords1 4).filter hit = [30,46,78,142,270,526,1038,2062,4110,8206,16398,54,86,150,278,534,1046,2070,4118,8214,16406,2086,2118,2182,2310,2566,3078,6150,10246,18438,538,1050,586,1098,778,1290,562,1074,658,1170,60,92,172,556,204,588,308,1076,340,1108,568,1080,600,1112,616,808,712,1224,840,1608,2632,4680,8776,16968,1136,1200,816,1328,1584,3120,5168,9264,17456,1232,2848,3264] := by
  change (((chooseMasks coords2 3).map (fun m => m ||| 2^1)) ++ chooseMasks coords2 4).filter hit = _
  rw [List.filter_append,lowStep1,lowTail2]
  rfl
private theorem lowStep0 :
    ((chooseMasks coords1 3).map (fun m => m ||| 2^0)).filter hit = lows0 := by decide +kernel
private theorem lowTail0 :
    (chooseMasks coords0 4).filter hit = [15,23,39,71,135,263,519,1031,2055,4103,8199,16391,27,75,267,51,147,99,291,195,387,29,141,525,277,1045,389,1157,773,1541,57,89,153,281,537,1049,2073,4121,8217,16409,201,585,393,777,305,1073,401,1169,417,801,449,1217,897,1409,2433,4481,8577,16769,30,46,78,142,270,526,1038,2062,4110,8206,16398,54,86,150,278,534,1046,2070,4118,8214,16406,2086,2118,2182,2310,2566,3078,6150,10246,18438,538,1050,586,1098,778,1290,562,1074,658,1170,60,92,172,556,204,588,308,1076,340,1108,568,1080,600,1112,616,808,712,1224,840,1608,2632,4680,8776,16968,1136,1200,816,1328,1584,3120,5168,9264,17456,1232,2848,3264] := by
  change (((chooseMasks coords1 3).map (fun m => m ||| 2^0)) ++ chooseMasks coords1 4).filter hit = _
  rw [List.filter_append,lowStep0,lowTail1]
  rfl
private def pool0 : List ℕ := [0]
private def pool1 : List ℕ := [64,32,2,1]
private theorem trans1 : refineSorted pool0 99 = pool1 := by decide +kernel
private def pool2 : List ℕ := [192,130,129,72,68,32,10,9,6,5]
private theorem trans2 : refineSorted pool1 172 = pool2 := by decide +kernel
private def pool3 : List ℕ := [386,385,288,266,265,192,146,145,96,72,68,48,36,26,25,6,5]
private theorem trans3 : refineSorted pool2 340 = pool3 := by decide +kernel
private def pool4 : List ℕ := [800,777,608,584,580,548,517,416,386,385,290,266,192,164,146,145,133,98,88,84,74,48,26,25,21,6]
private theorem trans4 : refineSorted pool3 658 = pool4 := by decide +kernel
private def pool5 : List ℕ := [1632,1604,1572,1541,1216,1188,1169,1157,1108,1072,1045,836,800,777,773,584,556,525,448,416,386,385,340,304,290,277,266,200,194,172,146,141,98,88,74,56,50,26,25,6]
private theorem trans5 : refineSorted pool4 1290 = pool5 := by decide +kernel
private def pool6 : List ℕ := [1632,1604,1572,1541,1440,1410,1314,1290,1216,1188,1170,1169,1157,1122,1112,1108,1098,1072,1050,1045,960,898,836,800,778,777,773,706,658,610,584,568,562,556,538,525,452,420,385,340,308,305,291,277,267,204,201,195,172,147,141,99,92,75,60,51,25,6]
private theorem trans6 : refineSorted pool5 1541 = pool6 := by decide +kernel
private def pool7 : List ℕ := [3680,3652,3620,3488,3458,3362,3264,3236,3170,3008,2946,2884,2848,2754,2658,2500,2468,2054,1633,1541,1448,1290,1232,1224,1217,1170,1169,1157,1112,1108,1098,1072,1050,1045,976,816,808,801,778,777,773,658,584,568,562,556,538,525,385,340,308,305,291,277,267,204,201,195,172,147,141,99,92,75,60,51,25,22,14,7]
private theorem trans7 : refineSorted pool6 2073 = pool7 := by decide +kernel
private theorem finalPool : initialSortedPool core = pool7 := by
  unfold initialSortedPool
  rw [seeds]
  change ([99,172,340,658,1290,1541,2073] : List ℕ).foldl refineSorted pool0 = _
  simp only [List.foldl_cons,List.foldl_nil,trans1,trans2,trans3,trans4,trans5,trans6,trans7]
def root : State := ⟨axes ++ axes,axes,[15,23,39,71,135,263,519,1031,2055,4103,8199,16391,27,75,267,51,147,99,291,195,387,29,141,525,277,1045,389,1157,773,1541,57,89,153,281,537,1049,2073,4121,8217,16409,201,585,393,777,305,1073,401,1169,417,801,449,1217,897,1409,2433,4481,8577,16769,30,46,78,142,270,526,1038,2062,4110,8206,16398,54,86,150,278,534,1046,2070,4118,8214,16406,2086,2118,2182,2310,2566,3078,6150,10246,18438,538,1050,586,1098,778,1290,562,1074,658,1170,60,92,172,556,204,588,308,1076,340,1108,568,1080,600,1112,616,808,712,1224,840,1608,2632,4680,8776,16968,1136,1200,816,1328,1584,3120,5168,9264,17456,1232,2848,3264],pool7⟩
theorem root_eq : State.initial core = root := by
  unfold State.initial root
  rw [seeds,range_eq,finalPool]
  exact congrArg (fun ls => State.mk (axes ++ axes) axes ls _) lowTail0
#print axioms root_eq
end CoverForty.SevenInit4
