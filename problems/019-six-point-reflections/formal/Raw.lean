import Dirs
import ChartProof

namespace ChartRaw

open ChartDirs

set_option maxRecDepth 6000

theorem out_link : ChartDirs.outList.toFinset = ChartPhys.forms := by
  decide +kernel

private def cells : List (List ℕ) := [
  [3,1,33,3,201,233,442,450,466,3,474,482,498,522,530,3,626,650,3,3,3,874,890,3],
  [5,3,25,193,3,225,434,442,192,458,466,3,490,506,514,345,618,634,642,465,553,866,464,882],
  [37,29,3,153,161,3,152,394,402,410,418,426,442,466,3,321,586,594,602,441,537,440,850,858],
  [3,197,157,3,1,33,154,170,194,3,202,210,234,258,266,3,442,466,3,3,3,818,842,3],
  [205,3,165,5,3,25,146,154,178,186,194,3,218,242,250,193,434,192,458,345,465,810,826,834],
  [237,229,3,37,29,3,98,106,114,122,130,138,154,194,3,153,152,402,410,321,441,786,794,802],
  [444,436,158,156,148,100,3,1,26,34,42,50,33,90,32,234,3,378,386,498,674,3,770,778],
  [452,444,396,172,156,108,5,3,10,18,26,34,25,24,82,218,193,362,370,490,666,465,754,762],
  [468,198,404,196,180,116,28,12,3,2,1,0,42,33,74,202,330,3,354,474,658,730,3,746],
  [3,460,412,3,188,124,36,20,4,3,2,1,34,66,33,3,322,346,3,3,3,722,738,3],
  [476,468,420,204,196,132,44,28,5,4,3,2,26,25,66,194,314,193,346,466,650,714,465,738],
  [484,3,428,212,3,140,52,36,6,5,4,3,18,58,25,186,306,338,193,458,642,706,344,465],
  [500,492,444,236,220,156,37,29,44,36,28,20,3,26,34,154,153,314,322,442,626,441,714,722],
  [524,508,468,260,244,196,92,30,37,68,29,60,28,3,2,130,282,153,298,418,610,682,441,698],
  [532,516,3,268,252,3,38,84,76,37,68,29,36,4,3,122,274,290,153,410,602,320,690,441],
  [3,349,325,3,197,157,236,220,204,3,196,188,156,132,124,3,154,194,3,3,3,626,650,3],
  [628,620,588,444,436,158,3,197,332,324,316,308,157,284,276,156,3,26,34,234,498,3,570,578],
  [652,636,596,468,198,404,380,364,3,348,197,340,316,157,292,196,28,3,2,202,474,546,3,562],
  [3,644,604,3,460,412,388,372,356,3,348,197,324,300,157,3,36,4,3,3,3,538,554,3],
  [3,469,445,3,349,325,500,492,476,3,468,460,444,420,412,3,236,204,3,3,3,442,466,3],
  [3,557,541,3,469,445,676,668,660,3,652,644,628,612,604,3,500,476,3,3,3,154,194,3],
  [876,868,446,820,812,788,3,469,732,724,716,708,445,684,326,628,3,548,540,444,156,3,26,34],
  [892,470,852,844,828,796,772,756,3,740,469,350,716,445,692,652,572,3,556,468,196,28,3,2],
  [3,884,860,3,836,804,780,764,748,3,740,469,724,700,445,3,580,564,3,3,3,36,4,3]
]

private def cell (i j : ℕ) : ℕ := (cells[i]!)[j]!

private def cellIndex (n : ℕ) : ℕ := n / 8

private def cellScale (n : ℕ) : ℤ := ((n % 8 : ℕ) : ℤ) - 3

private def check (i j : ℕ) : Bool :=
  let r := ChartPhys.sub outList[i]! outList[j]!
  if ChartProof.pivot r = 0 then true
  else
    let n := cell i j
    decide (cellIndex n < dirs.length ∧ cellScale n ≠ 0 ∧
      r = PrimeChart.scale (cellScale n) dirs[cellIndex n]!)

set_option maxHeartbeats 0 in
private theorem checks :
    (List.range 24).all (fun i => (List.range 24).all (check i)) = true := by
  decide +kernel

private theorem out_size : outList.length = 24 := by decide

theorem cover {r} (hr : r ∈ ChartProof.rows) (hp : ChartProof.pivot r ≠ 0) :
    ∃ j : Nat, j < dirs.length ∧ ∃ k : ℤ, k ≠ 0 ∧ r = PrimeChart.scale k dirs[j]! := by
  obtain ⟨⟨a, b⟩, hab, rfl⟩ := Finset.mem_image.mp hr
  have ⟨ha, hb⟩ := Finset.mem_product.mp hab
  rw [← out_link, List.mem_toFinset] at ha hb
  obtain ⟨i, hi, ha⟩ := List.mem_iff_getElem.mp ha
  obtain ⟨j, hj, hb⟩ := List.mem_iff_getElem.mp hb
  have hai : outList[i]! = a := (getElem!_pos outList i hi).trans ha
  have hbj : outList[j]! = b := (getElem!_pos outList j hj).trans hb
  have hir : i ∈ List.range 24 := List.mem_range.mpr (out_size ▸ hi)
  have hjr : j ∈ List.range 24 := List.mem_range.mpr (out_size ▸ hj)
  have hcheck := List.all_eq_true.mp (List.all_eq_true.mp checks i hir) j hjr
  simp only [check, hai, hbj, hp, ite_false, decide_eq_true_eq] at hcheck
  exact ⟨_, hcheck.1, _, hcheck.2.1, hcheck.2.2⟩

end ChartRaw
