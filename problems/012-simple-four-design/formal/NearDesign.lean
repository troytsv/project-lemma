import Std

namespace NearDesign13

-- Point i is bit i. Enumerate k-subsets by omitting or including the last point.
def subsets : Nat → Nat → List Nat
  | _, 0 => [0]
  | 0, _ + 1 => []
  | n + 1, k + 1 => subsets n (k+1) ++ (subsets n k).map (· + 2^n)

def starters : List Nat :=
  [857,287,461,715,497,1203,423,839,111,1237,1363,599,915,1325,745,219,245,693,187,679,315,825]

def blocks : List Nat := starters.flatMap fun b => (List.range 13).map fun i =>
  ((b * 2^i) % 8192) + b / 2^(13-i)

def multiplicity (family : List Nat) (q : Nat) : Nat :=
  family.countP (fun b => b &&& q == q)

set_option maxRecDepth 50000
set_option maxHeartbeats 8000000

theorem distinctBlocks : blocks.length = 286 ∧ blocks.Nodup := by decide +kernel

theorem sixPoints : blocks.all (fun b =>
  b < 8192 && ((List.range 13).countP b.testBit == 6)) = true := by decide +kernel

theorem tripleCounts : (subsets 13 3).all (fun q => multiplicity blocks q == 20) = true := by
  decide +kernel

def summary (queries : List Nat) : Nat × Nat × Nat × Nat :=
  let counts := queries.map (multiplicity blocks)
  (counts.count 5, counts.count 6, counts.count 7, counts.length)

def merge (s t : Nat × Nat × Nat × Nat) : Nat × Nat × Nat × Nat :=
  (s.1+t.1, s.2.1+t.2.1, s.2.2.1+t.2.2.1, s.2.2.2+t.2.2.2)

private theorem merge_summaries (a b : List Nat) : summary (a ++ b) = merge (summary a) (summary b) := by
  simp [summary, merge, List.count_append]

private theorem chunk0 : summary ((subsets 0 3).map (· + 2^0)) = (0,0,0,0) := by decide +kernel
private theorem chunk1 : summary ((subsets 1 3).map (· + 2^1)) = (0,0,0,0) := by decide +kernel
private theorem chunk2 : summary ((subsets 2 3).map (· + 2^2)) = (0,0,0,0) := by decide +kernel
private theorem chunk3 : summary ((subsets 3 3).map (· + 2^3)) = (0,1,0,1) := by decide +kernel
private theorem chunk4 : summary ((subsets 4 3).map (· + 2^4)) = (0,3,1,4) := by decide +kernel
private theorem chunk5 : summary ((subsets 5 3).map (· + 2^5)) = (1,8,1,10) := by decide +kernel
private theorem chunk6 : summary ((subsets 6 3).map (· + 2^6)) = (1,18,1,20) := by decide +kernel
private theorem chunk7 : summary ((subsets 7 3).map (· + 2^7)) = (2,31,2,35) := by decide +kernel
private theorem chunk8 : summary ((subsets 8 3).map (· + 2^8)) = (3,51,2,56) := by decide +kernel
private theorem chunk9 : summary ((subsets 9 3).map (· + 2^9)) = (4,76,4,84) := by decide +kernel
private theorem chunk10 : summary ((subsets 10 3).map (· + 2^10)) = (6,108,6,120) := by decide +kernel
private theorem chunk11 : summary ((subsets 11 3).map (· + 2^11)) = (10,145,10,165) := by decide +kernel
private theorem chunk12 : summary ((subsets 12 3).map (· + 2^12)) = (12,196,12,220) := by decide +kernel

theorem quadHistogram : summary (subsets 13 4) = (39,637,39,715) := by
  have step (n : Nat) : summary (subsets (n+1) 4) =
      merge (summary (subsets n 4)) (summary ((subsets n 3).map (· + 2^n))) :=
    merge_summaries _ _
  simp only [step, chunk0, chunk1, chunk2, chunk3, chunk4, chunk5, chunk6, chunk7, chunk8, chunk9, chunk10, chunk11, chunk12]
  rfl

end NearDesign13
