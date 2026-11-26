import NearPencilCore
import NearPencilWords

namespace CoverForty.PencilRows
open Finset Incidence

/-- Twelve low word types force every two-symbol residual center to use one ray. -/
private theorem regular_on_one_ray {B : Blocks} (full : ∀ i, (B i).card = 12)
    (cov : L14.CoversPairs B) {s : Fin 7 ↪ Point} (r : NearRays B s)
    (large : 12 ≤ (lowWords B).card) {x : Point} (reg : x ∈ regularCenters B s) :
    ∃ k, (row B x ∩ petalSet k).card = 2 ∧
      ∃ a b : Fin 3, ∀ w ∈ lowWords B, w k = a ∨ w k = b := by
  have card := (centerPetalPairs_degree B x).trans (mem_filter.mp reg).2
  obtain ⟨⟨i,a⟩,⟨j,b⟩,sep,eq⟩ := card_eq_two.mp card
  have hit (w : Word) (hw : w ∈ lowWords B) : w i = a ∨ w j = b := by
    obtain ⟨p,hp,h⟩ := centerPetalPairs_hits cov x hw
    rw [eq] at hp
    rcases mem_insert.mp hp with rfl | rest
    · exact Or.inl h
    · obtain rfl := mem_singleton.mp rest
      exact Or.inr h
  by_cases same : i = j
  · subst j
    have whole : ((centerPetalPairs B x).filter (fun p => p.1 = i)) = centerPetalPairs B x := by
      apply filter_true_of_mem
      intro p hp
      rw [eq] at hp
      rcases mem_insert.mp hp with rfl | rest
      · rfl
      · exact congrArg Prod.fst (mem_singleton.mp rest)
    exact ⟨i,(centerPetalPairs_ray_card B x i).symm.trans ((congrArg Finset.card whole).trans card),a,b,hit⟩
  · obtain ⟨anch,ar⟩ := near_anchors r
    exact (PencilCross.two_symbols_impossible_of_ne (lowWords B) large (low_words_intersect cov)
      (low_words_load_of_rays (fun i => (full i).le) cov anch ar) same a b hit).elim

theorem three_thin_if_twelve {B : Blocks} (full : ∀ i, (B i).card = 12) (cov : L14.CoversPairs B)
    {s : Fin 7 ↪ Point} (r : NearRays B s) (large : 12 ≤ (lowWords B).card) :
    ∃ thin : Finset (Fin 4), 3 ≤ thin.card ∧
      ∀ j ∈ thin, ∃ a b : Fin 3, ∀ w ∈ lowWords B, w j = a ∨ w j = b := by
  classical
  obtain ⟨S,sub,sc⟩ := exists_subset_card_eq (four_regular full cov r)
  let e := (equivFinOfCardEq sc).symm
  have reg (c : Fin 4) : (e c).val ∈ regularCenters B s := sub (e c).property
  choose rayOf mass allowed using fun c => regular_on_one_ray full cov r large (reg c)
  have room (j : Fin 4) : 2 * (univ.filter (fun c => rayOf c = j)).card ≤ if j = 0 then 5 else 2 := by
    let f (x : Point) := (row B x ∩ petalSet j).card
    have bound (c : Fin 4) : (if rayOf c = j then 2 else 0) ≤ f (e c) := by
      split_ifs with h
      · exact (h ▸ mass c).ge
      · exact Nat.zero_le _
    have h := sum_le_sum (s := univ) (fun c _ => bound c)
    rw [← sum_filter] at h
    have reindex : ∑ c : Fin 4, f (e c) = ∑ x ∈ S, f x := by
      rw [Equiv.sum_comp e (fun x : ↥S => f x)]
      exact sum_attach S f
    rw [reindex] at h
    have sub' : S ⊆ nearCenters B s := sub.trans (filter_subset _ _)
    have upper := (sum_le_sum_of_subset (f := f) sub').trans (near_ray_room full cov r j)
    simpa [Nat.mul_comm] using h.trans upper
  have small : ∀ g : Fin 4 → Fin 4,
      (∀ j, 2 * (univ.filter (fun c => g c = j)).card ≤ (if j = 0 then 5 else 2)) →
      3 ≤ (univ.image g).card := by decide +kernel
  refine ⟨univ.image rayOf,small rayOf room,?_⟩
  intro j hj
  obtain ⟨c,_,rfl⟩ := mem_image.mp hj
  exact allowed c

#print axioms three_thin_if_twelve

/-- With seven prescribed ray copies, at most eleven distinct exterior low
words occur, regardless of the two spare blocks or the higher-rank points. -/
theorem seven_ray_low_words_le_eleven {B : Blocks} (full : ∀ i, (B i).card = 12)
    (cov : L14.CoversPairs B) {s : Fin 7 ↪ Point} (r : NearRays B s) :
    (lowWords B).card ≤ 11 := by
  by_contra! large
  obtain ⟨thin,size,allowed⟩ := three_thin_if_twelve full cov r large
  have bound := three_thin_bound full cov thin size allowed
  omega

#print axioms seven_ray_low_words_le_eleven
end CoverForty.PencilRows
