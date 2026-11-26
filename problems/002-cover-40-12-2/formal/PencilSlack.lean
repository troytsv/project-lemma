import PencilCapacity

namespace CoverForty.PencilRows
open Finset Incidence

theorem total_petal_degree (B : Blocks) : ∑ x, petalDegree B x = ∑ i ∈ petalBlocks, (B i).card := by
  have count (x : Point) : petalDegree B x = ∑ i ∈ petalBlocks, if x ∈ B i then 1 else 0 := by
    rw [← sum_filter]
    have eq : petalBlocks.filter (fun i => x ∈ B i) = row B x ∩ petalBlocks := by
      ext i
      simp [row,and_comm]
    simp [eq,petalDegree]
  simp_rw [count]
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  simp

def localFloor (B : Blocks) (K : Finset Point) (x : Point) : ℕ :=
  if x ∈ K then 3 else if x ∈ B 0 then 2 else 4

theorem total_floor (B : Blocks) (K : Finset Point) (inside : K ⊆ B 0) :
    (∑ x, localFloor B K x) + 2*(B 0).card = 160 + K.card := by
  have floor1 : (∑ x ∈ K, localFloor B K x) = 3*K.card := by
    calc _ = ∑ _ ∈ K, 3 := sum_congr rfl (fun x hx => by simp [localFloor,hx])
         _ = _ := by simp [Nat.mul_comm]
  have floor2 : (∑ x ∈ B 0 \ K, localFloor B K x) = 2*(B 0 \ K).card := by
    calc _ = ∑ _ ∈ B 0 \ K, 2 := sum_congr rfl (fun x hx => by
              simp [localFloor,(mem_sdiff.mp hx).1,(mem_sdiff.mp hx).2])
         _ = _ := by simp [Nat.mul_comm]
  have floor3 : (∑ x ∈ univ \ B 0, localFloor B K x) = 4*(univ \ B 0).card := by
    calc _ = ∑ _ ∈ univ \ B 0, 4 := sum_congr rfl (fun x hx => by
              have out := (mem_sdiff.mp hx).2
              have outsideK : x ∉ K := fun a => out (inside a)
              simp [localFloor,out,outsideK])
         _ = _ := by simp [Nat.mul_comm]
  have a := sum_sdiff (f := localFloor B K) inside
  have b := sum_sdiff (f := localFloor B K) (subset_univ (B 0))
  have c := card_sdiff_add_card_eq_card inside
  have e := card_sdiff_add_card_eq_card (subset_univ (B 0))
  simp only [card_univ,Fintype.card_fin] at e
  omega

/-- In a full cover even the high points must share the residual allowance of
eight minus the number of marked pencil copies. -/
theorem pencil_slack {B : Blocks} (full : ∀ i, (B i).card = 12) (cov : L14.CoversPairs B)
    (anch : Fin 4 → Point) (rays : ∀ j, row B (anch j) = ray j) (K : Finset Point)
    (copies : ∀ x ∈ K, ∃ j, row B x = ray j) :
    (∑ x, (petalDegree B x - localFloor B K x)) + K.card = 8 := by
  have cap (i : Block) := (full i).le
  have inside : K ⊆ B 0 := by
    intro x hx
    obtain ⟨j,eq⟩ := copies x hx
    have center : (0 : Block) ∈ row B x := eq ▸ mem_insert_self ..
    exact (mem_filter.mp center).2
  have ray_three : ∀ j, (ray j ∩ petalBlocks).card = 3 := by decide +kernel
  have le (x : Point) : localFloor B K x ≤ petalDegree B x := by
    by_cases hx : x ∈ K
    · obtain ⟨j,eq⟩ := copies x hx
      simp [localFloor,hx,petalDegree,eq,ray_three]
    · by_cases center : x ∈ B 0
      · simpa [localFloor,hx,center] using every_point_two_petals cap cov anch rays x
      · simpa [localFloor,hx,center] using outside_four_petals cov anch rays x center
  have total := total_petal_degree B
  have twelve : petalBlocks.card = 12 := by decide +kernel
  simp only [full,sum_const,smul_eq_mul,twelve] at total
  have floor := total_floor B K inside
  rw [full] at floor
  have split : (∑ x, (petalDegree B x - localFloor B K x)) + ∑ x, localFloor B K x =
      ∑ x, petalDegree B x := by
    rw [← sum_add_distrib]
    exact sum_congr rfl (fun x _ => Nat.sub_add_cancel (le x))
  omega

#print axioms pencil_slack

/-- With four doubled rays, the twelve petal columns are fully accounted for,
point by point, including on all higher-rank points. -/
theorem saturated_pencil {B : Blocks} (full : ∀ i, (B i).card = 12) (cov : L14.CoversPairs B)
    (slots : Fin 4 × Bool ↪ Point) (rays : ∀ j b, row B (slots (j,b)) = ray j) :
    ∀ x, petalDegree B x = localFloor B (SmallCore.fixedPoints slots) x := by
  let K := SmallCore.fixedPoints slots
  have copies (x : Point) (hx : x ∈ K) : ∃ j, row B x = ray j := by
    obtain ⟨⟨j,b⟩,_,rfl⟩ := mem_map.mp hx
    exact ⟨j,rays j b⟩
  let anc (j : Fin 4) := slots (j,false)
  have ar (j : Fin 4) : row B (anc j) = ray j := rays j false
  have sum := pencil_slack full cov anc ar K copies
  have k8 : K.card = 8 := SmallCore.fixedPoints_card slots
  rw [k8] at sum
  intro x
  have atMost := single_le_sum (s := univ) (f := fun y => petalDegree B y - localFloor B K y)
    (fun _ _ => Nat.zero_le _) (mem_univ x)
  have hi : petalDegree B x ≤ localFloor B K x := by omega
  apply Nat.le_antisymm hi
  by_cases hx : x ∈ K
  · obtain ⟨j,eq⟩ := copies x hx
    have three : (ray j ∩ petalBlocks).card = 3 := (by decide +kernel : ∀ k, (ray k ∩ petalBlocks).card = 3) j
    change localFloor B K x ≤ _
    simp [localFloor,hx,petalDegree,eq,three]
  · by_cases center : x ∈ B 0
    · exact (show localFloor B K x = 2 by simp [localFloor,hx,center]) ▸
        every_point_two_petals (fun i => (full i).le) cov anc ar x
    · exact (show localFloor B K x = 4 by simp [localFloor,hx,center]) ▸
        outside_four_petals cov anc ar x center

#print axioms saturated_pencil

theorem outside_is_word {B : Blocks} (full : ∀ i, (B i).card = 12) (cov : L14.CoversPairs B)
    (slots : Fin 4 × Bool ↪ Point) (rays : ∀ j b, row B (slots (j,b)) = ray j)
    (x : Point) (outside : x ∉ B 0) : ∃ w, row B x ∩ petalBlocks = wordRow w := by
  obtain ⟨w,sub⟩ := outside_contains_word cov (fun j => slots (j,false)) (fun j => rays j false) x outside
  have notCopy : x ∉ SmallCore.fixedPoints slots := by
    intro hx
    obtain ⟨⟨j,b⟩,_,eq⟩ := mem_map.mp hx
    have center : (0 : Block) ∈ row B (slots (j,b)) := rays j b ▸ mem_insert_self ..
    exact outside (eq ▸ (mem_filter.mp center).2)
  have size := saturated_pencil full cov slots rays x
  simp only [localFloor,ite_eq_right notCopy,ite_eq_right outside] at size
  exact ⟨w,(eq_of_subset_of_card_le sub (by rw [word_size]; exact size.le)).symm⟩

#print axioms outside_is_word
end CoverForty.PencilRows
