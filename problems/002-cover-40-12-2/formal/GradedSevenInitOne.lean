import GradedNumeric

namespace CoverForty.SevenInit1
open Incidence BranchPrice GradedPrice
set_option maxRecDepth 100000
set_option maxHeartbeats 0
def core : Fin 7 → ℕ := ![15,113,897,1172,2210,4370,7169]
private def axes : List ℕ := [15,113,897,1172,2210,4370,7169]
private theorem seeds : List.ofFn core = axes := by decide +kernel
private def hit (m : Nat) := axes.all (fun t => (m &&& t) != 0)

private def coords0 : List Block := [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14]
private def lows0 : List ℕ := [15,23,39,71,135,263,519,1031,2055,4103,8199,16391,27,139,1035,51,83,147,275,531,1043,2067,4115,8211,16403,163,1059,195,1091,387,643,1155,2179,4227,8323,16515,1283,1539,3075,5123,9219,17411,53,149,2069,293,4133,389,4229,2309,6149,57,153,2073,393,4233,113,177,305,561,1073,2097,4145,8241,16433,209,2129,401,657,1169,2193,4241,8337,16529,2321,2577,3089,6161,10257,18449,417,4257,1313,5153,449,4289,897,1409,2433,4481,8577,16769,4737,5249,6273,12417,20609,3329,7169]
private def coords1 : List Block := [1,2,3,4,5,6,7,8,9,10,11,12,13,14]
private def lows1 : List ℕ := [1170,2194,4242,1298,2322,4370,1554,2578,4626,1186,2210,4258,1314,1570,1218,2242,4290,1346,1602]
private def coords2 : List Block := [2,3,4,5,6,7,8,9,10,11,12,13,14]
private def lows2 : List ℕ := [1172,2196,4244,2324,2580,4260,1316,2340,4388,4644,4292,2372]
private def coords3 : List Block := [3,4,5,6,7,8,9,10,11,12,13,14]
private def lows3 : List ℕ := [1176,2200,4248,2328,2584,4264,1320,4296]
private def coords4 : List Block := [4,5,6,7,8,9,10,11,12,13,14]
private def lows4 : List ℕ := []
private def coords5 : List Block := [5,6,7,8,9,10,11,12,13,14]
private def lows5 : List ℕ := []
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
    (chooseMasks coords5 4).filter hit = [] := by
  change (((chooseMasks coords6 3).map (fun m => m ||| 2^5)) ++ chooseMasks coords6 4).filter hit = _
  rw [List.filter_append,lowStep5,lowTail6]
  rfl
private theorem lowStep4 :
    ((chooseMasks coords5 3).map (fun m => m ||| 2^4)).filter hit = lows4 := by decide +kernel
private theorem lowTail4 :
    (chooseMasks coords4 4).filter hit = [] := by
  change (((chooseMasks coords5 3).map (fun m => m ||| 2^4)) ++ chooseMasks coords5 4).filter hit = _
  rw [List.filter_append,lowStep4,lowTail5]
  rfl
private theorem lowStep3 :
    ((chooseMasks coords4 3).map (fun m => m ||| 2^3)).filter hit = lows3 := by decide +kernel
private theorem lowTail3 :
    (chooseMasks coords3 4).filter hit = [1176,2200,4248,2328,2584,4264,1320,4296] := by
  change (((chooseMasks coords4 3).map (fun m => m ||| 2^3)) ++ chooseMasks coords4 4).filter hit = _
  rw [List.filter_append,lowStep3,lowTail4]
  rfl
private theorem lowStep2 :
    ((chooseMasks coords3 3).map (fun m => m ||| 2^2)).filter hit = lows2 := by decide +kernel
private theorem lowTail2 :
    (chooseMasks coords2 4).filter hit = [1172,2196,4244,2324,2580,4260,1316,2340,4388,4644,4292,2372,1176,2200,4248,2328,2584,4264,1320,4296] := by
  change (((chooseMasks coords3 3).map (fun m => m ||| 2^2)) ++ chooseMasks coords3 4).filter hit = _
  rw [List.filter_append,lowStep2,lowTail3]
  rfl
private theorem lowStep1 :
    ((chooseMasks coords2 3).map (fun m => m ||| 2^1)).filter hit = lows1 := by decide +kernel
private theorem lowTail1 :
    (chooseMasks coords1 4).filter hit = [1170,2194,4242,1298,2322,4370,1554,2578,4626,1186,2210,4258,1314,1570,1218,2242,4290,1346,1602,1172,2196,4244,2324,2580,4260,1316,2340,4388,4644,4292,2372,1176,2200,4248,2328,2584,4264,1320,4296] := by
  change (((chooseMasks coords2 3).map (fun m => m ||| 2^1)) ++ chooseMasks coords2 4).filter hit = _
  rw [List.filter_append,lowStep1,lowTail2]
  rfl
private theorem lowStep0 :
    ((chooseMasks coords1 3).map (fun m => m ||| 2^0)).filter hit = lows0 := by decide +kernel
private theorem lowTail0 :
    (chooseMasks coords0 4).filter hit = [15,23,39,71,135,263,519,1031,2055,4103,8199,16391,27,139,1035,51,83,147,275,531,1043,2067,4115,8211,16403,163,1059,195,1091,387,643,1155,2179,4227,8323,16515,1283,1539,3075,5123,9219,17411,53,149,2069,293,4133,389,4229,2309,6149,57,153,2073,393,4233,113,177,305,561,1073,2097,4145,8241,16433,209,2129,401,657,1169,2193,4241,8337,16529,2321,2577,3089,6161,10257,18449,417,4257,1313,5153,449,4289,897,1409,2433,4481,8577,16769,4737,5249,6273,12417,20609,3329,7169,1170,2194,4242,1298,2322,4370,1554,2578,4626,1186,2210,4258,1314,1570,1218,2242,4290,1346,1602,1172,2196,4244,2324,2580,4260,1316,2340,4388,4644,4292,2372,1176,2200,4248,2328,2584,4264,1320,4296] := by
  change (((chooseMasks coords1 3).map (fun m => m ||| 2^0)) ++ chooseMasks coords1 4).filter hit = _
  rw [List.filter_append,lowStep0,lowTail1]
  rfl
private def pool0 : List ℕ := [0]
private def pool1 : List ℕ := [8,4,2,1]
private theorem trans1 : refineSorted pool0 15 = pool1 := by decide +kernel
private def pool2 : List ℕ := [72,68,66,40,36,34,24,20,18,1]
private theorem trans2 : refineSorted pool1 113 = pool2 := by decide +kernel
private def pool3 : List ℕ := [584,580,578,552,548,546,536,532,530,328,324,322,296,292,290,280,276,274,200,196,194,168,164,162,152,148,146,1]
private theorem trans3 : refineSorted pool2 897 = pool3 := by decide +kernel
private def pool4 : List ℕ := [1608,1602,1576,1570,1352,1346,1320,1314,1025,580,548,536,532,530,324,292,280,276,274,200,196,194,168,164,162,152,148,146,129,17,5]
private theorem trans4 : refineSorted pool3 1172 = pool4 := by decide +kernel
private def pool5 : List ℕ := [3656,3400,3073,2628,2584,2580,2372,2328,2324,2065,2053,1602,1576,1570,1346,1320,1314,1057,1027,582,568,548,530,326,312,292,274,200,196,194,168,164,162,152,148,146,129,49,37,19,7]
private theorem trans5 : refineSorted pool4 2210 = pool5 := by decide +kernel
private def pool6 : List ℕ := [7752,7169,6724,6149,5672,5153,4644,4296,4292,4264,4260,4225,4133,3400,3329,2584,2580,2372,2328,2324,2309,2065,1602,1570,1346,1320,1314,1313,1027,582,568,564,550,530,456,452,424,385,326,312,292,274,194,162,152,148,146,145,131,49,19,7]
private theorem trans6 : refineSorted pool5 4370 = pool6 := by decide +kernel
private def pool7 : List ℕ := [7752,7169,6724,6149,5672,5153,4678,4664,4644,4626,4422,4408,4388,4370,4296,4292,4290,4264,4260,4258,4248,4244,4242,4225,4133,3400,3329,2630,2598,2584,2580,2578,2504,2472,2372,2340,2328,2324,2322,2309,2242,2210,2200,2196,2194,2065,1602,1592,1588,1570,1554,1480,1476,1346,1320,1316,1314,1313,1298,1218,1186,1176,1172,1170,1027,385,293,145,131,49,19,7]
private theorem trans7 : refineSorted pool6 7169 = pool7 := by decide +kernel
private theorem finalPool : initialSortedPool core = pool7 := by
  unfold initialSortedPool
  rw [seeds]
  change ([15,113,897,1172,2210,4370,7169] : List ℕ).foldl refineSorted pool0 = _
  simp only [List.foldl_cons,List.foldl_nil,trans1,trans2,trans3,trans4,trans5,trans6,trans7]
def root : State := ⟨axes ++ axes,axes,[15,23,39,71,135,263,519,1031,2055,4103,8199,16391,27,139,1035,51,83,147,275,531,1043,2067,4115,8211,16403,163,1059,195,1091,387,643,1155,2179,4227,8323,16515,1283,1539,3075,5123,9219,17411,53,149,2069,293,4133,389,4229,2309,6149,57,153,2073,393,4233,113,177,305,561,1073,2097,4145,8241,16433,209,2129,401,657,1169,2193,4241,8337,16529,2321,2577,3089,6161,10257,18449,417,4257,1313,5153,449,4289,897,1409,2433,4481,8577,16769,4737,5249,6273,12417,20609,3329,7169,1170,2194,4242,1298,2322,4370,1554,2578,4626,1186,2210,4258,1314,1570,1218,2242,4290,1346,1602,1172,2196,4244,2324,2580,4260,1316,2340,4388,4644,4292,2372,1176,2200,4248,2328,2584,4264,1320,4296],pool7⟩
theorem root_eq : State.initial core = root := by
  unfold State.initial root
  rw [seeds,range_eq,finalPool]
  exact congrArg (fun ls => State.mk (axes ++ axes) axes ls _) lowTail0
#print axioms root_eq
end CoverForty.SevenInit1
