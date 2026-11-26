import PencilCross
import PencilPopulation

/-! The physical four-double pencil cannot put all four center points in both spares. -/
namespace CoverForty.PencilRows
open Finset Incidence

def centerPetalPairs (B : Blocks) (x : Point) : Finset (Fin 4 × Fin 3) :=
  univ.filter (fun p => petal p.1 p.2 ∈ row B x)

private def pairBlock (p : Fin 4 × Fin 3) := petal p.1 p.2
private theorem pairBlock_inj : Function.Injective pairBlock := petal_inj

theorem centerPetalPairs_degree (B : Blocks) (x : Point) :
    (centerPetalPairs B x).card = petalDegree B x := by
  have im : (centerPetalPairs B x).image pairBlock = row B x ∩ petalBlocks := by
    ext i
    constructor
    · rintro hi
      obtain ⟨p, hp, rfl⟩ := mem_image.mp hi
      exact mem_inter.mpr ⟨(mem_filter.mp hp).2, mem_image_of_mem _ (mem_univ p)⟩
    · intro hi
      obtain ⟨p, _, rfl⟩ := mem_image.mp (mem_inter.mp hi).2
      exact mem_image_of_mem _ (mem_filter.mpr ⟨mem_univ _, (mem_inter.mp hi).1⟩)
  change _ = (row B x ∩ petalBlocks).card
  rw [← im, card_image_of_injective _ pairBlock_inj]

theorem centerPetalPairs_card {B : Blocks} (full : ∀ i, (B i).card = 12) (cov : L14.CoversPairs B)
    {slots : Fin 4 × Bool ↪ Point} (r : Rays B slots) {x : Point} (hx : x ∈ centers B slots) :
    (centerPetalPairs B x).card = 2 :=
  (centerPetalPairs_degree B x).trans (center_petals full cov r hx)

theorem centerPetalPairs_ray_card (B : Blocks) (x : Point) (k : Fin 4) :
    ((centerPetalPairs B x).filter (fun p => p.1 = k)).card = (row B x ∩ petalSet k).card := by
  have im : ((centerPetalPairs B x).filter (fun p => p.1 = k)).image pairBlock = row B x ∩ petalSet k := by
    ext i
    constructor
    · intro hi
      obtain ⟨⟨j,a⟩, hp, rfl⟩ := mem_image.mp hi
      obtain ⟨hp, hj⟩ := mem_filter.mp hp
      change j = k at hj
      subst j
      exact mem_inter.mpr ⟨(mem_filter.mp hp).2, mem_image_of_mem _ (mem_univ a)⟩
    · intro hi
      obtain ⟨a, _, rfl⟩ := mem_image.mp (mem_inter.mp hi).2
      have hp : (k,a) ∈ centerPetalPairs B x := by
        unfold centerPetalPairs
        exact mem_filter.mpr ⟨mem_univ _, (mem_inter.mp hi).1⟩
      have hm : (k,a) ∈ (centerPetalPairs B x).filter (fun p => p.1 = k) :=
        mem_filter.mpr ⟨hp, rfl⟩
      exact mem_image_of_mem pairBlock hm
  rw [← im, card_image_of_injective _ pairBlock_inj]

theorem centerPetalPairs_hits {B : Blocks} (cov : L14.CoversPairs B) (x : Point)
    {w : Word} (hw : w ∈ lowWords B) : ∃ p ∈ centerPetalPairs B x, w p.1 = p.2 := by
  obtain ⟨y, _, hy⟩ := word_mem.mp hw
  obtain ⟨i, hi⟩ := card_pos.mp (positive_hits cov x y)
  obtain ⟨left, right⟩ := mem_inter.mp hi
  rw [hy] at right
  obtain ⟨k, _, rfl⟩ := mem_image.mp right
  exact ⟨(k,w k), mem_filter.mpr ⟨mem_univ _, left⟩, rfl⟩

theorem centerPetalPairs_mass {B : Blocks} (full : ∀ i, (B i).card = 12) (cov : L14.CoversPairs B)
    {slots : Fin 4 × Bool ↪ Point} (r : Rays B slots) (C : Fin 4 ≃ ↥(centers B slots)) (k : Fin 4) :
    ∑ c : Fin 4, ((centerPetalPairs B (C c)).filter fun p => p.1 = k).card = 2 := by
  simp_rw [centerPetalPairs_ray_card]
  let f (x : ↥(centers B slots)) := (row B x ∩ petalSet k).card
  change ∑ c : Fin 4, f (C c) = 2
  rw [Equiv.sum_comp]
  change ∑ x ∈ (centers B slots).attach, (row B x ∩ petalSet k).card = 2
  exact (sum_attach (centers B slots) (fun x => (row B x ∩ petalSet k).card)).trans
    (residual_petal_load full cov r k)

theorem no_all_high {B : Blocks} (full : ∀ i, (B i).card = 12) (cov : L14.CoversPairs B)
    {slots : Fin 4 × Bool ↪ Point} (r : Rays B slots) (d4 : (ElevenCore.doubledTypes B).card = 4)
    (both : centers B slots ⊆ B 13 ∩ B 14) : False := by
  classical
  let C := (Finset.equivFinOfCardEq (sizes full r).2).symm
  exact PencilCross.center_pairs_impossible (lowWords B) (four_spare_overlap_large full cov r d4 both)
    (low_words_intersect cov) (low_words_load (fun i => (full i).le) cov r)
    (fun c => centerPetalPairs B (C c)) (fun c => centerPetalPairs_card full cov r (C c).property)
    (centerPetalPairs_mass full cov r C) (fun c _ hw => centerPetalPairs_hits cov (C c) hw)

#print axioms no_all_high

end CoverForty.PencilRows
