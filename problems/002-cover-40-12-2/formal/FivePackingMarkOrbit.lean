import FivePackingMark

namespace CoverForty.FivePacking
open Finset SmallCore Incidence

structure MarkWitness where
  source : Nat
  target : Nat
  coords : Block → Block
  labels : Fin 5 → Fin 5

def MarkWitness.Correct (w : MarkWitness) : Prop :=
  w.target ∈ [1188,1316,24579] ∧ Function.Injective w.coords ∧ Function.Injective w.labels ∧
  (decode w.source).image w.coords = decode w.target ∧
  ∀ j, (core j).image w.coords = core (w.labels j)

instance (w : MarkWitness) : Decidable w.Correct := by unfold MarkWitness.Correct Function.Injective; infer_instance

def cheapPool := (univ.powersetCard 4).filter fun T : Mask =>
  (∀ j, (core j ∩ T).Nonempty) ∧ ∑ j, rowExcess (core j) T ≤ 1

theorem mark_of_table (table : List MarkWitness)
    (complete : cheapPool = (table.map fun w => decode w.source).toFinset)
    (checked : ∀ w ∈ table, w.Correct)
    {F : Finset Mask} (fit : Admissible base F) (size : F.card = 10) :
    ∃ T ∈ F, ∃ m ∈ [1188,1316,24579], ∃ e : Equiv.Perm Block, ∃ s : Equiv.Perm (Fin 5),
      T.map e.toEmbedding = decode m ∧ ∀ j, (core j).map e.toEmbedding = core (s j) := by
  obtain ⟨T,ht,low⟩ := cheap_singleton fit size
  have hit (j : Fin 5) : (core j ∩ T).Nonempty :=
    fit.hits_prefix (core j) (Multiset.mem_map.mpr ⟨(j,false),by simp,rfl⟩) T ht
  have inside : T ∈ cheapPool :=
    mem_filter.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _,fit.rank_four T ht⟩,hit,low⟩
  rw [complete] at inside
  obtain ⟨w,hw,eq⟩ := List.mem_map.mp (List.mem_toFinset.mp inside)
  obtain ⟨range,ec,es,extra,rows⟩ := checked w hw
  let e := Equiv.ofBijective w.coords (Finite.injective_iff_bijective.mp ec)
  let s := Equiv.ofBijective w.labels (Finite.injective_iff_bijective.mp es)
  refine ⟨T,ht,w.target,range,e,s,?_,?_⟩
  · rw [← eq,Finset.map_eq_image]
    exact extra
  · intro j
    rw [Finset.map_eq_image]
    exact rows j

end CoverForty.FivePacking
