import PeriodInsertion
import EvenStep

namespace PetersenGap.StepFour

private def a : List (Fin 3) := [0,1,0,1,2]
private def b : List (Fin 3) := [0,1,2]

/-- The suffix contains at most three consecutive copies of b. -/
private def digits (n : ℕ) : List (Fin 3) :=
  let t := (2*n) % 5
  let s := (n - 3*t) / 5
  if t = 4 then
    (List.replicate (s-1) a).flatten ++ b ++ a ++ (List.replicate 3 b).flatten
  else (List.replicate s a).flatten ++ (List.replicate t b).flatten

private def flatWord (n i : ℕ) : Col := (0,(digits n)[i]?.getD 0)

private def exceptional : ℕ → List Col
  | 9 => [(2,1), (2,0), (2,2), (2,0), (1,2), (2,2), (1,2), (2,1), (2,2)]
  | 12 => [(1,2), (2,1), (2,2), (0,1), (2,2), (0,2), (2,1), (1,0), (0,2), (2,2), (0,2), (2,0)]
  | 17 => [(2,1), (1,2), (0,1), (1,1), (1,2), (0,1), (1,0), (1,2), (0,1), (0,1), (2,1), (1,1), (0,1), (1,0), (1,1), (1,2), (1,0)]
  | _ => []

private def smallWord (n i : ℕ) : Col := (exceptional n)[i]?.getD (0,0)

private theorem flatWords (n : ℕ) (hn : 9 ≤ n) (h9 : n ≠ 9) (h12 : n ≠ 12) (h17 : n ≠ 17) :
    ∃ w, GoodWord n 4 w ∧ ∀ i, (w i).1 = 0 := by
  by_cases small : n ≤ 19
  · refine ⟨flatWord n,?_,fun _ => rfl⟩
    interval_cases n <;> first | contradiction | decide +kernel
  by_cases mid : n = 22 ∨ n = 27
  · refine ⟨flatWord n,?_,fun _ => rfl⟩
    rcases mid with rfl | rfl <;> decide +kernel
  have cases : ∃ u r : ℕ, (u=18 ∨ u=20 ∨ u=21 ∨ u=24 ∨ u=32) ∧ n=u+5*r := by
    have h : n%5 = 0 ∨ n%5 = 1 ∨ n%5 = 2 ∨ n%5 = 3 ∨ n%5 = 4 := by omega
    rcases h with h|h|h|h|h
    · exact ⟨20,n/5-4,by decide,by omega⟩
    · exact ⟨21,n/5-4,by decide,by omega⟩
    · exact ⟨32,n/5-6,by decide,by omega⟩
    · exact ⟨18,n/5-3,by decide,by omega⟩
    · exact ⟨24,n/5-4,by decide,by omega⟩
  obtain ⟨u,r,hu,rfl⟩ := cases
  have hlen : 3*4+5 ≤ u := by omega
  have seed : GoodWord u 4 (flatWord u) ∧ matchingPrefix 12 5 (flatWord u) := by
    rcases hu with rfl|rfl|rfl|rfl|rfl <;> decide +kernel
  obtain ⟨v,hv,_,letters⟩ := extendByPeriod (by decide : 0 < 4) hlen _ seed.1 seed.2 r
  refine ⟨v,hv,fun i => ?_⟩
  obtain ⟨j,hj⟩ := letters i
  rw [hj]
  rfl

/-- Outside the three small orders the entire outer rim may receive the minimum label. -/
theorem constantOuter (n : ℕ) (hn : 9 ≤ n) (h9 : n ≠ 9) (h12 : n ≠ 12) (h17 : n ≠ 17) :
    ∃ l : Vertex n → Fin 3, Admissible (petersen n 4) (fun v => (l v).val) ∧
      ∀ z : ZMod n, l (z,false) = 0 := by
  obtain ⟨w,hw,hzero⟩ := flatWords n hn h9 h12 h17
  refine ⟨fun v => ⟨wordLabel w v,wordLabel_lt w v⟩,goodWord_admissible (by decide) (by omega) hw,?_⟩
  intro z
  apply Fin.ext
  exact congrArg Fin.val (hzero z.val)

/-- The gap-vertex number of every admissible generalized Petersen graph with step four. -/
theorem gapNumber (n : ℕ) (hn : 9 ≤ n) :
    IsLeast {q | HasGapLabeling (petersen n 4) q} 3 := by
  refine ⟨?_,?_⟩
  · by_cases small : n = 9 ∨ n = 12 ∨ n = 17
    · apply goodWord_hasThree (by decide) (by omega) (w := smallWord n)
      rcases small with rfl|rfl|rfl <;> decide +kernel
    · obtain ⟨l,h,_⟩ := constantOuter n hn (by omega) (by omega) (by omega)
      exact ⟨l,h⟩
  · intro q hq
    by_contra! hsmall
    exact evenStep_noTwo (by decide : 0 < 4) (by omega : 2*4 < n) (by decide : Even 4)
      (by omega : q ≤ 2) hq

end PetersenGap.StepFour
