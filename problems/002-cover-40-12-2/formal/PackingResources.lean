import SmallCoreOrbitSearch
import SmallCoreOrbit
import PackingTree

namespace CoverForty.SmallCore
open Finset Incidence

/-- Necessary local tests used by the five-core color certificates. -/
def resourceFit (P : Prefix) : Prop :=
  (∀ T ∈ P.toFinset, prefixCharge P T ≤ 8) ∧
  (∀ T ∈ P.toFinset, ∀ S ∈ P.toFinset, (T ∩ S).Nonempty) ∧
  ∀ i, prefixLoad P i ≤ 12

instance (P : Prefix) : Decidable (resourceFit P) := by unfold resourceFit; infer_instance

theorem resourceFit_of_good {P : Prefix} (h : PrefixGood P) : resourceFit P :=
  ⟨h.1,h.2.1,h.2.2.2⟩

theorem resourceFit_mono {P Q : Prefix} (h : resourceFit Q) (sub : P ≤ Q) : resourceFit P := by
  have mem : P.toFinset ⊆ Q.toFinset := fun _ hp =>
    Multiset.mem_toFinset.mpr (Multiset.mem_of_le sub (Multiset.mem_toFinset.mp hp))
  have costs (t : Mask) : prefixCharge P t ≤ prefixCharge Q t := by
    obtain ⟨_,rfl⟩ := Multiset.le_iff_exists_add.mp sub
    simp [prefixCharge,Multiset.map_add,Multiset.sum_add]
  exact ⟨fun t ht => (costs t).trans (h.1 t (mem ht)),
    fun t ht s hs => h.2.1 t (mem ht) s (mem hs),
    fun i => (Multiset.card_le_card (Multiset.filter_le_filter (fun T => i ∈ T) sub)).trans (h.2.2 i)⟩

theorem resourceFit_move (e : Equiv.Perm Block) {P : Prefix} (h : resourceFit P) :
    resourceFit (P.map (move e)) := by
  have pre {U : Mask} (u : U ∈ (P.map (move e)).toFinset) : ∃ T ∈ P.toFinset, move e T = U := by
    simpa using u
  refine ⟨?_,?_,?_⟩
  · intro U hu
    obtain ⟨T,ht,rfl⟩ := pre hu
    simpa [prefixCharge,Multiset.map_map,Function.comp_def,move_excess] using h.1 T ht
  · intro U hu V hv
    obtain ⟨T,ht,rfl⟩ := pre hu
    obtain ⟨S,hs,rfl⟩ := pre hv
    obtain ⟨i,hi⟩ := h.2.1 T ht S hs
    exact ⟨e i,mem_inter.mpr ⟨mem_map.mpr ⟨i,(mem_inter.mp hi).1,rfl⟩,
      mem_map.mpr ⟨i,(mem_inter.mp hi).2,rfl⟩⟩⟩
  · intro i
    obtain ⟨j,rfl⟩ := e.surjective i
    simpa [prefixLoad,Multiset.filter_map,Function.comp_def,move] using h.2.2 j

theorem fixed_base_invariant {base : Prefix} (e : Equiv.Perm Block) (fix : base.map (move e) = base)
    (F : Finset Mask) (h : resourceFit (base + F.val)) :
    resourceFit (base + (F.map (Equiv.finsetCongr e).toEmbedding).val) := by
  have all := resourceFit_move e h
  rw [Multiset.map_add,fix] at all
  exact all

theorem fixed_base_hereditary (base : Prefix) (F : Finset Mask) (fit : resourceFit (base + F.val))
    (Q : Finset Mask) (sub : Q ⊆ F) : resourceFit (base + Q.val) :=
  resourceFit_mono fit (add_le_add_right (Finset.val_le_iff.mpr sub) _)

#print axioms fixed_base_invariant
end CoverForty.SmallCore
