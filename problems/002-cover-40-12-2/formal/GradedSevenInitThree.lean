import GradedNumeric

namespace CoverForty.SevenInit3
open Incidence BranchPrice GradedPrice
set_option maxRecDepth 100000
set_option maxHeartbeats 0
def core : Fin 7 → ℕ := ![225,338,396,519,1049,2090,4148]
private def axes : List ℕ := [225,338,396,519,1049,2090,4148]
private theorem seeds : List.ofFn core = axes := by decide +kernel
private def hit (m : Nat) := axes.all (fun t => (m &&& t) != 0)

private def coords0 : List Block := [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14]
private def lows0 : List ℕ := [15,23,39,71,135,263,519,1031,2055,4103,8199,16391,27,43,4107,147,275,163,291,4227,4355,29,77,269,53,2069,101,293,2117,2309,57,89,153,281,537,1049,2073,4121,8217,16409,105,297,4169,4361,177,305,2193,2321,225,353,417,801,1313,2337,4385,8481,16673,6401]
private def coords1 : List Block := [1,2,3,4,5,6,7,8,9,10,11,12,13,14]
private def lows1 : List ℕ := [46,78,142,54,86,150,1062,1094,1158,58,90,154,106,170,298,554,1066,2090,4138,8234,16426,4170,4234,178,306,210,338,402,658,1170,2194,4242,8338,16530,1186,1314,5250]
private def coords2 : List Block := [2,3,4,5,6,7,8,9,10,11,12,13,14]
private def lows2 : List ℕ := [60,92,156,108,300,204,332,588,1100,2124,4172,8268,16460,396,116,180,308,564,1076,2100,4148,8244,16436,2132,2196,1124,1316,3140]
private def coords3 : List Block := [3,4,5,6,7,8,9,10,11,12,13,14]
private def lows3 : List ℕ := [568,600,664,616,808,4680]
private def coords4 : List Block := [4,5,6,7,8,9,10,11,12,13,14]
private def lows4 : List ℕ := [688,816,2704]
private def coords5 : List Block := [5,6,7,8,9,10,11,12,13,14]
private def lows5 : List ℕ := [1824]
private def coords6 : List Block := [6,7,8,9,10,11,12,13,14]
private def lows6 : List ℕ := []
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
    (chooseMasks coords6 4).filter hit = [] := by
  change (((chooseMasks coords7 3).map (fun m => m ||| 2^6)) ++ chooseMasks coords7 4).filter hit = _
  rw [List.filter_append,lowStep6,lowTail7]
  rfl
private theorem lowStep5 :
    ((chooseMasks coords6 3).map (fun m => m ||| 2^5)).filter hit = lows5 := by decide +kernel
private theorem lowTail5 :
    (chooseMasks coords5 4).filter hit = [1824] := by
  change (((chooseMasks coords6 3).map (fun m => m ||| 2^5)) ++ chooseMasks coords6 4).filter hit = _
  rw [List.filter_append,lowStep5,lowTail6]
  rfl
private theorem lowStep4 :
    ((chooseMasks coords5 3).map (fun m => m ||| 2^4)).filter hit = lows4 := by decide +kernel
private theorem lowTail4 :
    (chooseMasks coords4 4).filter hit = [688,816,2704,1824] := by
  change (((chooseMasks coords5 3).map (fun m => m ||| 2^4)) ++ chooseMasks coords5 4).filter hit = _
  rw [List.filter_append,lowStep4,lowTail5]
  rfl
private theorem lowStep3 :
    ((chooseMasks coords4 3).map (fun m => m ||| 2^3)).filter hit = lows3 := by decide +kernel
private theorem lowTail3 :
    (chooseMasks coords3 4).filter hit = [568,600,664,616,808,4680,688,816,2704,1824] := by
  change (((chooseMasks coords4 3).map (fun m => m ||| 2^3)) ++ chooseMasks coords4 4).filter hit = _
  rw [List.filter_append,lowStep3,lowTail4]
  rfl
private theorem lowStep2 :
    ((chooseMasks coords3 3).map (fun m => m ||| 2^2)).filter hit = lows2 := by decide +kernel
private theorem lowTail2 :
    (chooseMasks coords2 4).filter hit = [60,92,156,108,300,204,332,588,1100,2124,4172,8268,16460,396,116,180,308,564,1076,2100,4148,8244,16436,2132,2196,1124,1316,3140,568,600,664,616,808,4680,688,816,2704,1824] := by
  change (((chooseMasks coords3 3).map (fun m => m ||| 2^2)) ++ chooseMasks coords3 4).filter hit = _
  rw [List.filter_append,lowStep2,lowTail3]
  rfl
private theorem lowStep1 :
    ((chooseMasks coords2 3).map (fun m => m ||| 2^1)).filter hit = lows1 := by decide +kernel
private theorem lowTail1 :
    (chooseMasks coords1 4).filter hit = [46,78,142,54,86,150,1062,1094,1158,58,90,154,106,170,298,554,1066,2090,4138,8234,16426,4170,4234,178,306,210,338,402,658,1170,2194,4242,8338,16530,1186,1314,5250,60,92,156,108,300,204,332,588,1100,2124,4172,8268,16460,396,116,180,308,564,1076,2100,4148,8244,16436,2132,2196,1124,1316,3140,568,600,664,616,808,4680,688,816,2704,1824] := by
  change (((chooseMasks coords2 3).map (fun m => m ||| 2^1)) ++ chooseMasks coords2 4).filter hit = _
  rw [List.filter_append,lowStep1,lowTail2]
  rfl
private theorem lowStep0 :
    ((chooseMasks coords1 3).map (fun m => m ||| 2^0)).filter hit = lows0 := by decide +kernel
private theorem lowTail0 :
    (chooseMasks coords0 4).filter hit = [15,23,39,71,135,263,519,1031,2055,4103,8199,16391,27,43,4107,147,275,163,291,4227,4355,29,77,269,53,2069,101,293,2117,2309,57,89,153,281,537,1049,2073,4121,8217,16409,105,297,4169,4361,177,305,2193,2321,225,353,417,801,1313,2337,4385,8481,16673,6401,46,78,142,54,86,150,1062,1094,1158,58,90,154,106,170,298,554,1066,2090,4138,8234,16426,4170,4234,178,306,210,338,402,658,1170,2194,4242,8338,16530,1186,1314,5250,60,92,156,108,300,204,332,588,1100,2124,4172,8268,16460,396,116,180,308,564,1076,2100,4148,8244,16436,2132,2196,1124,1316,3140,568,600,664,616,808,4680,688,816,2704,1824] := by
  change (((chooseMasks coords1 3).map (fun m => m ||| 2^0)) ++ chooseMasks coords1 4).filter hit = _
  rw [List.filter_append,lowStep0,lowTail1]
  rfl
private def pool0 : List ℕ := [0]
private def pool1 : List ℕ := [128,64,32,1]
private theorem trans1 : refineSorted pool0 225 = pool1 := by decide +kernel
private def pool2 : List ℕ := [384,288,257,144,130,64,48,34,17,3]
private theorem trans2 : refineSorted pool1 338 = pool2 := by decide +kernel
private def pool3 : List ℕ := [384,320,288,257,192,144,130,72,68,56,52,42,38,25,21,11,7]
private theorem trans3 : refineSorted pool2 396 = pool3 := by decide +kernel
private def pool4 : List ℕ := [896,832,800,704,656,584,568,388,322,292,290,257,193,148,145,130,74,73,68,52,42,38,25,21,11,7]
private theorem trans4 : refineSorted pool3 519 = pool4 := by decide +kernel
private def pool5 : List ℕ := [1920,1856,1824,1728,1412,1346,1316,1314,1154,1092,1062,904,848,816,808,656,584,568,396,338,306,300,257,193,148,146,145,138,131,84,76,74,73,69,52,42,25,21,11,7]
private theorem trans5 : refineSorted pool4 1049 = pool5 := by decide +kernel
private def pool6 : List ℕ := [3968,3904,3776,3460,3140,2896,2704,2305,2241,2196,2193,2132,2117,2069,1824,1760,1346,1316,1314,1154,1124,1094,1062,904,816,808,688,664,584,568,396,338,306,300,289,265,259,225,177,156,146,138,131,101,86,76,74,73,52,42,25,11,7]
private theorem trans6 : refineSorted pool5 2090 = pool6 := by decide +kernel
private def pool7 : List ℕ := [8064,8000,7872,6401,6337,5442,5250,5000,4680,4361,4355,4234,4227,4170,4169,4107,3460,3140,2896,2704,2321,2309,2196,2193,2132,2117,2069,1824,1760,1316,1314,1186,1158,1124,1094,1062,816,808,688,664,616,600,568,396,338,306,300,289,275,269,225,177,163,156,146,142,105,101,90,86,76,52,42,25,7]
private theorem trans7 : refineSorted pool6 4148 = pool7 := by decide +kernel
private theorem finalPool : initialSortedPool core = pool7 := by
  unfold initialSortedPool
  rw [seeds]
  change ([225,338,396,519,1049,2090,4148] : List ℕ).foldl refineSorted pool0 = _
  simp only [List.foldl_cons,List.foldl_nil,trans1,trans2,trans3,trans4,trans5,trans6,trans7]
def root : State := ⟨axes ++ axes,axes,[15,23,39,71,135,263,519,1031,2055,4103,8199,16391,27,43,4107,147,275,163,291,4227,4355,29,77,269,53,2069,101,293,2117,2309,57,89,153,281,537,1049,2073,4121,8217,16409,105,297,4169,4361,177,305,2193,2321,225,353,417,801,1313,2337,4385,8481,16673,6401,46,78,142,54,86,150,1062,1094,1158,58,90,154,106,170,298,554,1066,2090,4138,8234,16426,4170,4234,178,306,210,338,402,658,1170,2194,4242,8338,16530,1186,1314,5250,60,92,156,108,300,204,332,588,1100,2124,4172,8268,16460,396,116,180,308,564,1076,2100,4148,8244,16436,2132,2196,1124,1316,3140,568,600,664,616,808,4680,688,816,2704,1824],pool7⟩
theorem root_eq : State.initial core = root := by
  unfold State.initial root
  rw [seeds,range_eq,finalPool]
  exact congrArg (fun ls => State.mk (axes ++ axes) axes ls _) lowTail0
#print axioms root_eq
end CoverForty.SevenInit3
