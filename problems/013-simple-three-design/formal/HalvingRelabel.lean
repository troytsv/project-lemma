import HalvingExhaust

namespace Design16.Halving
open Finset

def relabel (labels : Equiv.Perm Point) (H : Family) : Family :=
  H.map labels.finsetCongr.toEmbedding

theorem relabel_count (labels : Equiv.Perm Point) (H : Family) (t : Block) :
    countAcross (relabel labels H) (labels.finsetCongr t) = countAcross H t := by
  unfold countAcross relabel
  rw [filter_map,card_map]
  congr 1
  ext B
  simp [Function.comp_def, Equiv.finsetCongr_apply]

theorem relabel_index (labels : Equiv.Perm Point) {r : Nat} {H : Family} (h : Index r H) :
    Index r (relabel labels H) := by
  refine ⟨?_,?_⟩
  · intro B hB
    obtain ⟨b,hb,rfl⟩ := mem_map.mp hB
    simpa [Equiv.finsetCongr_apply] using h.1 b hb
  · intro t ht
    obtain ⟨q,rfl⟩ := labels.finsetCongr.surjective t
    rw [relabel_count]
    exact h.2 q (by simpa [Equiv.finsetCongr_apply] using ht)

theorem relabel_subset (labels : Equiv.Perm Point) {H K : Family} (h : K ⊆ H) :
    relabel labels K ⊆ relabel labels H := map_subset_map.mpr h

theorem relabel_halving (labels : Equiv.Perm Point) (K : Family)
    (h : ∀ t : Block, t.card = 3 → countAcross K t = 5) :
    ∀ t : Block, t.card = 3 → countAcross (relabel labels K) t = 5 := by
  intro t ht
  obtain ⟨q,rfl⟩ := labels.finsetCongr.surjective t
  rw [relabel_count]
  exact h q (by simpa [Equiv.finsetCongr_apply] using ht)

end Design16.Halving
