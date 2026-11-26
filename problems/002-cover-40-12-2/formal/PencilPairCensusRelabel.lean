import PencilPairCensus

namespace CoverForty.PencilRows
open Finset

private theorem census_relabel (exact : Bool) (n maxPairs : Nat)
    (normalized : ∀ W : Finset Word, W.card = n → (fun _ => 0) ∈ W →
      (∀ w ∈ W, ∀ v ∈ W, w ≠ v →
        (univ.filter fun j => w j = v j).card = 1 ∨ (univ.filter fun j => w j = v j).card = 2) →
      (W.filter (fun w => (univ.filter fun j => (0 : Fin 3) = w j).card = 2)).card ≤ 2 →
      (pairCovers W exact).card ≤ maxPairs ∧
        ∀ P ∈ pairCovers W exact, ∀ p ∈ P, ∀ q ∈ P, p.1 = q.1)
    (W : Finset Word) (size : W.card = n) (t : Word) (root : t ∈ W)
    (dist : ∀ w ∈ W, ∀ v ∈ W, w ≠ v →
      (univ.filter fun j => w j = v j).card = 1 ∨ (univ.filter fun j => w j = v j).card = 2)
    (mark : (W.filter (fun w => (univ.filter fun j => t j = w j).card = 2)).card ≤ 2) :
    (pairCovers W exact).card ≤ maxPairs ∧
      ∀ P ∈ pairCovers W exact, ∀ p ∈ P, ∀ q ∈ P, p.1 = q.1 := by
  classical
  let f (j : Fin 4) := Equiv.swap (t j) (0 : Fin 3)
  let relabel (w : Word) : Word := fun j => f j (w j)
  have word_inj : Function.Injective relabel := by
    intro w v eq
    exact funext fun j => (f j).injective (congrFun eq j)
  let W₀ := W.image relabel
  have root_zero : relabel t = (fun _ => 0) := by
    funext j
    exact Equiv.swap_apply_left (t j) 0
  have eq_at (w v : Word) (j : Fin 4) : relabel w j = relabel v j ↔ w j = v j :=
    (f j).injective.eq_iff
  have same_agreement (w v : Word) :
      (univ.filter fun j => relabel w j = relabel v j).card =
        (univ.filter fun j => w j = v j).card := by simp only [eq_at]
  have root_agreement (w : Word) :
      (univ.filter fun j => (0 : Fin 3) = relabel w j).card =
        (univ.filter fun j => t j = w j).card := by
    simpa only [show ∀ j, relabel t j = 0 from congrFun root_zero] using same_agreement t w
  have Wmark : (W₀.filter (fun w => (univ.filter fun j => (0 : Fin 3) = w j).card = 2)) =
      (W.filter (fun w => (univ.filter fun j => t j = w j).card = 2)).image relabel := by
    ext u
    constructor
    · intro hu
      obtain ⟨hu,hits⟩ := mem_filter.mp hu
      obtain ⟨w,hw,rfl⟩ := mem_image.mp hu
      rw [root_agreement] at hits
      exact mem_image_of_mem _ (mem_filter.mpr ⟨hw,hits⟩)
    · intro hu
      obtain ⟨w,hw,rfl⟩ := mem_image.mp hu
      obtain ⟨hw,hits⟩ := mem_filter.mp hw
      exact mem_filter.mpr ⟨mem_image_of_mem _ hw,by rw [root_agreement,hits]⟩
  obtain ⟨bound,ray⟩ := normalized W₀ ((card_image_of_injective _ word_inj).trans size)
    (root_zero ▸ mem_image_of_mem relabel root)
    (by
      intro u hu v hv ne
      obtain ⟨w,hw,rfl⟩ := mem_image.mp hu
      obtain ⟨z,hz,rfl⟩ := mem_image.mp hv
      rw [same_agreement]
      exact dist w hw z hz (fun eq => ne (congrArg relabel eq)))
    (by rw [Wmark,card_image_of_injective _ word_inj]; exact mark)
  let endpoint : Endpoint ↪ Endpoint :=
    ⟨fun p => (p.1,f p.1 p.2),by
      rintro ⟨j,a⟩ ⟨k,b⟩ eq
      obtain rfl : j = k := congrArg Prod.fst eq
      exact congrArg (Prod.mk j) ((f j).injective (congrArg Prod.snd eq))⟩
  have mapped (P : Finset Endpoint) (hP : P ∈ pairCovers W exact) :
      P.map endpoint ∈ pairCovers W₀ exact := by
    obtain ⟨two,hits⟩ := mem_filter.mp hP
    have card := (mem_powersetCard.mp two).2
    refine mem_filter.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _,by rw [card_map,card]⟩,?_⟩
    intro u hu
    obtain ⟨w,hw,rfl⟩ := mem_image.mp hu
    have eq (p : Endpoint) : relabel w (endpoint p).1 = (endpoint p).2 ↔ w p.1 = p.2 :=
      (f p.1).injective.eq_iff
    have hit := hits w hw
    cases exact
    · change ∃ p ∈ P, w p.1 = p.2 at hit
      obtain ⟨p,hp,h⟩ := hit
      exact ⟨endpoint p,mem_map_of_mem _ hp,(eq p).mpr h⟩
    · change (P.filter fun p => w p.1 = p.2).card = 1 at hit
      change ((P.map endpoint).filter fun p => relabel w p.1 = p.2).card = 1
      rw [filter_map,card_map]
      simpa only [Function.comp_apply,eq] using hit
  exact ⟨(card_le_card_of_injOn (map endpoint) mapped (fun _ _ _ _ e => map_injective endpoint e)).trans bound,
    fun P hP p hp q hq => ray _ (mapped P hP) (endpoint p) (mem_map_of_mem _ hp)
      (endpoint q) (mem_map_of_mem _ hq)⟩

/-- Seven words with a marked word of at most two double agreements have at most
two exact two-symbol covers. Every such cover lies on a single ray. -/
theorem seven_exact_pair_census_of_mark (W : Finset Word) (size : W.card = 7)
    (t : Word) (root : t ∈ W)
    (dist : ∀ w ∈ W, ∀ v ∈ W, w ≠ v →
      (univ.filter fun j => w j = v j).card = 1 ∨ (univ.filter fun j => w j = v j).card = 2)
    (mark : (W.filter (fun w => (univ.filter fun j => t j = w j).card = 2)).card ≤ 2) :
    (pairCovers W true).card ≤ 2 ∧
      ∀ P ∈ pairCovers W true, ∀ p ∈ P, ∀ q ∈ P, p.1 = q.1 :=
  census_relabel true 7 2 seven_exact_pair_census W size t root dist mark

/-- Eight words with a marked word of at most two double agreements have at most
one two-symbol cover. Any such cover lies on a single ray. -/
theorem eight_hit_pair_census_of_mark (W : Finset Word) (size : W.card = 8)
    (t : Word) (root : t ∈ W)
    (dist : ∀ w ∈ W, ∀ v ∈ W, w ≠ v →
      (univ.filter fun j => w j = v j).card = 1 ∨ (univ.filter fun j => w j = v j).card = 2)
    (mark : (W.filter (fun w => (univ.filter fun j => t j = w j).card = 2)).card ≤ 2) :
    (pairCovers W false).card ≤ 1 ∧
      ∀ P ∈ pairCovers W false, ∀ p ∈ P, ∀ q ∈ P, p.1 = q.1 :=
  census_relabel false 8 1 eight_hit_pair_census W size t root dist mark

#print axioms seven_exact_pair_census_of_mark
#print axioms eight_hit_pair_census_of_mark
end CoverForty.PencilRows
