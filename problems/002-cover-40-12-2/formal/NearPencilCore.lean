import PencilAllHigh

/-! Three doubled rays and one singleton ray through the same block. -/
namespace CoverForty.PencilRows
open Finset Incidence

def nearLabel : Fin 7 → Fin 4 := ![0,1,2,3,1,2,3]
abbrev NearRays (B : Blocks) (s : Fin 7 ↪ Point) :=
  ∀ u, row B (s u) = ray (nearLabel u)
def nearCopies (s : Fin 7 ↪ Point) := univ.map s
def nearCenters (B : Blocks) (s : Fin 7 ↪ Point) := B 0 \ nearCopies s
def regularCenters (B : Blocks) (s : Fin 7 ↪ Point) :=
  (nearCenters B s).filter fun x => petalDegree B x = 2

theorem near_anchors {B : Blocks} {s : Fin 7 ↪ Point} (r : NearRays B s) :
    ∃ a : Fin 4 → Point, ∀ j, row B (a j) = ray j := by
  refine ⟨fun j => s (Fin.castLE (by decide : 4 ≤ 7) j), fun j => ?_⟩
  rw [r]
  exact congrArg ray ((by decide +kernel : ∀ i : Fin 4, nearLabel (Fin.castLE (by decide : 4 ≤ 7) i) = i) j)

theorem near_inside {B : Blocks} {s : Fin 7 ↪ Point} (r : NearRays B s) :
    nearCopies s ⊆ B 0 := by
  intro x hx
  obtain ⟨j,_,rfl⟩ := mem_map.mp hx
  exact (mem_filter.mp (r j ▸ mem_insert_self 0 _ : 0 ∈ row B (s j))).2

theorem near_center_card {B : Blocks} (full : ∀ i, (B i).card = 12)
    {s : Fin 7 ↪ Point} (r : NearRays B s) : (nearCenters B s).card = 5 := by
  rw [nearCenters,card_sdiff_of_subset (near_inside r),nearCopies,card_map,card_univ,full]
  decide

/-- At least four of the five remaining center points occupy exactly two petal slots. -/
theorem four_regular {B : Blocks} (full : ∀ i, (B i).card = 12) (cov : L14.CoversPairs B)
    {s : Fin 7 ↪ Point} (r : NearRays B s) : 4 ≤ (regularCenters B s).card := by
  obtain ⟨a,ar⟩ := near_anchors r
  have copies (x : Point) (hx : x ∈ nearCopies s) : ∃ j, row B x = ray j := by
    obtain ⟨j,_,rfl⟩ := mem_map.mp hx
    exact ⟨_,r j⟩
  have total := pencil_slack full cov a ar (nearCopies s) copies
  have seven : (nearCopies s).card = 7 := by simp [nearCopies]
  let E := nearCenters B s \ regularCenters B s
  have pos (x : Point) (hx : x ∈ E) : 1 ≤ petalDegree B x - localFloor B (nearCopies s) x := by
    obtain ⟨hc,hn⟩ := mem_sdiff.mp hx
    have ne : petalDegree B x ≠ 2 := fun h => hn (mem_filter.mpr ⟨hc,h⟩)
    have lower := every_point_two_petals (fun i => (full i).le) cov a ar x
    have eq : localFloor B (nearCopies s) x = 2 := by
      simp [localFloor,(mem_sdiff.mp hc).2,(mem_sdiff.mp hc).1]
    omega
  have bound : E.card ≤ ∑ x, (petalDegree B x - localFloor B (nearCopies s) x) := by
    calc _ = ∑ _ ∈ E, 1 := by simp
         _ ≤ ∑ x ∈ E, _ := sum_le_sum pos
         _ ≤ _ := sum_le_sum_of_subset (subset_univ E)
  have cut := card_sdiff_add_card_eq_card (filter_subset (fun x => petalDegree B x = 2) (nearCenters B s))
  change E.card + (regularCenters B s).card = (nearCenters B s).card at cut
  have five := near_center_card full r
  omega

/-- A doubled ray leaves two slots for all residual centers, the singleton ray five.
Any additional exterior incidences on a ray reduce these allowances. -/
theorem near_ray_room {B : Blocks} (full : ∀ i, (B i).card = 12) (cov : L14.CoversPairs B)
    {s : Fin 7 ↪ Point} (r : NearRays B s) (j : Fin 4) :
    ∑ x ∈ nearCenters B s, (row B x ∩ petalSet j).card ≤ if j = 0 then 5 else 2 := by
  let n (x : Point) := (row B x ∩ petalSet j).card
  have cs : (petalSet j).card = 3 := (by decide +kernel : ∀ i, (petalSet i).card = 3) j
  have total : ∑ x, n x = 36 := by
    have cell (x : Point) : n x = ∑ i ∈ petalSet j, if x ∈ B i then 1 else 0 := by
      rw [← sum_filter]
      have eq : (petalSet j).filter (fun i => x ∈ B i) = row B x ∩ petalSet j := by
        ext i; simp [row,and_comm]
      simp [n,eq]
    simp_rw [cell]
    rw [sum_comm]
    simp [full,cs]
  have fixed : ∑ x ∈ nearCopies s, n x = (if j = 0 then 3 else 6) := by
    rw [nearCopies,sum_map]
    change ∑ u : Fin 7, (row B (s u) ∩ petalSet j).card = _
    simp_rw [r]
    exact (by decide +kernel : ∀ k : Fin 4,
      ∑ u : Fin 7, (ray (nearLabel u) ∩ petalSet k).card = (if k = 0 then 3 else 6)) j
  obtain ⟨a,ar⟩ := near_anchors r
  have positive (x : Point) (hx : x ∈ exterior B) : 1 ≤ n x := by
    obtain ⟨w,hw⟩ := outside_contains_word cov a ar x (mem_sdiff.mp hx).2
    have h := hw (mem_image_of_mem (fun i => petal i (w i)) (mem_univ j))
    exact card_pos.mpr ⟨_,mem_inter.mpr ⟨(mem_inter.mp h).1,mem_image_of_mem _ (mem_univ (w j))⟩⟩
  have extSize : (exterior B).card = 28 := by
    simp [exterior,card_sdiff_of_subset (subset_univ _),full]
  have ex : 28 ≤ ∑ x ∈ exterior B, n x := by
    calc 28 = ∑ _ ∈ exterior B, 1 := by simp [extSize]
         _ ≤ _ := sum_le_sum positive
  have cut := sum_sdiff (f := n) (near_inside r)
  have outside := sum_sdiff (f := n) (subset_univ (B 0))
  change (∑ x ∈ exterior B, n x) + _ = _ at outside
  change (∑ x ∈ nearCenters B s, n x) + _ = _ at cut
  change (∑ x ∈ nearCenters B s, n x) ≤ _
  split_ifs at fixed ⊢ <;> omega

#print axioms four_regular
#print axioms near_ray_room
end CoverForty.PencilRows
