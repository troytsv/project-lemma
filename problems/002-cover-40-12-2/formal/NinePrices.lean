import PriceCertificate

namespace CoverForty.PriceCertificate
open Finset Incidence

def nine1Lines : Fin 9 → List Block := ![[0,1,2,3],[0,4,5,6],[0,7,8,9],[3,4,7,10],[1,5,8,10],[1,6,7,11],[2,4,8,11],[1,4,9,12],[0,10,11,12]]
private def nine1Coords : Block → ℕ := ![0,0,0,0,0,3,3,0,0,0,0,0,0,0,0]
private def nine1Extra : Fin 9 → ℕ := ![2,0,1,1,0,0,1,1,1]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem nine1Check : ∀ (a : Fin 8) (q z : Fin 32),
    maskPass nine1Lines nine1Coords nine1Extra 3 (a.val*1024+q.val*32+z.val) := by
  decide +kernel

theorem exclude_nine1 {B : Blocks} (cap : ∀ i, (B i).card ≤ 12)
    (cov : L14.CoversPairs B) (slots : Fin 9 × Bool ↪ Point)
    (realizes : ∀ j c, row B (slots (j,c)) = (nine1Lines j).toFinset) : False :=
  exclude_doubled_core B cap cov _ (by decide) slots realizes nine1Coords nine1Extra 3
    (pointwise_of_mask_check nine1Lines (by decide) nine1Coords nine1Extra
      (by decide) (by decide) 3 nine1Check) (by decide)

#print axioms exclude_nine1

def nine2Lines : Fin 9 → List Block := ![[0,1,2,3],[0,4,5,6],[0,7,8,9],[2,5,7,10],[1,4,9,10],[1,6,7,11],[2,4,8,11],[1,5,8,12],[0,10,11,12]]
private def nine2Coords : Block → ℕ := ![0,0,0,12,0,0,6,0,0,6,0,0,6,0,0]
private def nine2Extra : Fin 9 → ℕ := ![9,4,4,6,4,4,6,4,4]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem nine2Check : ∀ (a : Fin 8) (q z : Fin 32),
    maskPass nine2Lines nine2Coords nine2Extra 18 (a.val*1024+q.val*32+z.val) := by
  decide +kernel

theorem exclude_nine2 {B : Blocks} (cap : ∀ i, (B i).card ≤ 12)
    (cov : L14.CoversPairs B) (slots : Fin 9 × Bool ↪ Point)
    (realizes : ∀ j c, row B (slots (j,c)) = (nine2Lines j).toFinset) : False :=
  exclude_doubled_core B cap cov _ (by decide) slots realizes nine2Coords nine2Extra 18
    (pointwise_of_mask_check nine2Lines (by decide) nine2Coords nine2Extra
      (by decide) (by decide) 18 nine2Check) (by decide)

#print axioms exclude_nine2

def eight1Lines : Fin 8 → List Block := ![[0,1,2,3],[0,4,5,6],[0,7,8,9],[2,4,7,10],[1,5,8,10],[1,6,7,11],[1,4,9,12],[0,10,11,12]]
private def eight1Coords : Block → ℕ := ![0,0,3,3,0,0,0,0,0,0,0,0,0,0,0]
private def eight1Extra : Fin 8 → ℕ := ![1,1,1,0,1,1,1,1]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem eight1Check : ∀ (a : Fin 8) (q z : Fin 32),
    maskPass eight1Lines eight1Coords eight1Extra 3 (a.val*1024+q.val*32+z.val) := by
  decide +kernel

theorem exclude_eight1 {B : Blocks} (cap : ∀ i, (B i).card ≤ 12)
    (cov : L14.CoversPairs B) (slots : Fin 8 × Bool ↪ Point)
    (realizes : ∀ j c, row B (slots (j,c)) = (eight1Lines j).toFinset) : False :=
  exclude_doubled_core B cap cov _ (by decide) slots realizes eight1Coords eight1Extra 3
    (pointwise_of_mask_check eight1Lines (by decide) eight1Coords eight1Extra
      (by decide) (by decide) 3 eight1Check) (by decide)

#print axioms exclude_eight1

end CoverForty.PriceCertificate
