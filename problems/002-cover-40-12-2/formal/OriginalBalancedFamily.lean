import OriginalFrameAudit

namespace CoverForty.Incidence
open Finset LowTrade ElevenCore

/-- In a full cover, a balanced reorientation of two or more disjoint
matched pairs would produce a second full cover with two distinct doubled
types. This allows either side of a pair to be doubled initially. -/
theorem no_balanced_partner_family {J : Type*} [Fintype J] {B : Blocks}
    (full : ∀ i, (B i).card = 12) (cov : L14.CoversPairs B)
    (allOne : ∀ D : Blocks, (∀ i, (D i).card = 12) → L14.CoversPairs D →
      (doubledTypes D).card ≤ 1)
    (two : 2 ≤ Fintype.card J) (donor target : J → Point)
    (di : Function.Injective donor) (ti : Function.Injective (fun j => row B (target j)))
    (apart : ∀ j k, donor j ≠ target k) (four : ∀ j, rank B (target j) = 4)
    (tails heads : J → Block) (cores : J → Finset Block)
    (source : ∀ j, row B (donor j) = insert (tails j) (cores j))
    (dest : ∀ j, row B (target j) = insert (heads j) (cores j))
    (ts : ∀ j, tails j ∉ cores j) (hs : ∀ j, heads j ∉ cores j)
    (flow : ∀ i, (∑ j, if tails j = i then 1 else 0 : ℕ) =
      ∑ j, if heads j = i then 1 else 0) : False := by
  classical
  have : Nonempty J := Fintype.card_pos_iff.mp (by omega)
  let idx := Function.invFun donor
  have back (j : J) : idx (donor j) = j := Function.leftInverse_invFun di j
  let P := univ.image donor
  let f (x : Point) := target (idx x)
  have onP {x} (hx : x ∈ P) : donor (idx x) = x := by
    obtain ⟨j,_,rfl⟩ := mem_image.mp hx
    rw [back]
  have count (w : J → Block) (i : Block) :
      (P.filter (fun x => w (idx x) = i)).card = ∑ j, if w j = i then 1 else 0 := by
    rw [card_filter, sum_image (fun _ _ _ _ eq => di eq)]
    simp only [back]
  have balancedRows : balanced B P f := balanced_triple_exchange
    (fun x => tails (idx x)) (fun x => heads (idx x)) (fun x => cores (idx x))
    (fun x hx => (congrArg (row B) (onP hx)).symm.trans (source _))
    (fun x _ => dest (idx x)) (fun x _ => ts (idx x)) (fun x _ => hs (idx x))
    (fun i => by simpa only [count] using flow i)
  let D := replaceRows B P f
  have doubled (j : J) : row B (target j) ∈ doubledTypes D := by
    have inP : donor j ∈ P := mem_image_of_mem _ (mem_univ j)
    have outP : target j ∉ P := by
      rintro h
      obtain ⟨k,_,eq⟩ := mem_image.mp h
      exact apart k j eq
    refine mem_doubledTypes.mpr ⟨four j,donor j,target j,apart j j,?_,?_⟩
    · simp only [D,row_replace,ite_eq_left inP,f,back]
    · simp only [D,row_replace,ite_eq_right outP]
  have sub : univ.image (fun j => row B (target j)) ⊆ doubledTypes D :=
    image_subset_iff.mpr (fun j _ => doubled j)
  have n := card_le_card sub
  rw [card_image_of_injective _ ti, card_univ] at n
  have bound := allOne D (fun i => (sizes_replace balancedRows i).trans (full i))
    (cover_replace cov P f)
  omega

#print axioms no_balanced_partner_family
end CoverForty.Incidence
