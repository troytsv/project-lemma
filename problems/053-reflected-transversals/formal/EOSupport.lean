import TMDefs
import CCCommon

namespace CriticalJoin.Terminal
open Finset RealPrice Restrict Restrict.Common Greedy
set_option autoImplicit false
universe u v
variable {α : Type u} {ι : Type v} [DecidableEq α]
variable {I : Finset ι} {F : ι → Finset α} {W U S : Finset α} {x : ι → ℝ}

namespace Singleton

/-- Geometry of a singleton touching a triple. The confinement is on the
current trace, and is asserted for every incident ID independently. -/
theorem localize
    (small : ∀ j ∈ active I F U, (F j ∩ U).card ≤ 3)
    (side : EndSide I F U S) (one : S.card = 1)
    {i : ι} (hi : i ∈ active I F S) (triple : (F i ∩ U).card = 3) :
    ∃ a ∈ U, ∃ z ∈ U, a ≠ z ∧ ∃ G ⊆ U, G.card = 4 ∧ rank I F G ≤ 2 ∧
      (∀ j ∈ active I F U, a ∈ F j ∨ z ∈ F j → F j ∩ U ⊆ G) ∧
      (∀ j ∈ active I F U, a ∈ F j → z ∈ F j → F j ∩ U = {a,z}) := by
  classical
  obtain ⟨a, rfl⟩ := card_eq_one.mp one
  obtain ⟨_, T, ⟨three, k, hk, kt⟩, sep, z, hz, omitAt⟩ := side
  obtain ⟨au, out⟩ := mem_sdiff.mp (sep.1 (mem_singleton_self a))
  have tz : T ⊆ U := kt ▸ inter_subset_right
  have az : a ≠ z := fun e => out (e.symm ▸ hz)
  have ia : a ∈ F i := by
    obtain ⟨_, y, hy, fy⟩ := mem_active.mp hi
    exact (mem_singleton.mp hy) ▸ fy
  have bound : rank I F (insert a T) ≤ 2 := by
    have sub : ({i,k} : Finset ι) ⊆ I :=
      insert_subset (mem_active.mp hi).1 (singleton_subset_iff.mpr hk)
    have hit : ∀ y ∈ insert a T, ∃ j ∈ ({i,k} : Finset ι), y ∈ F j := by
      intro y hy
      rcases mem_insert.mp hy with eq | mem
      · exact ⟨i, mem_insert_self _ _, eq.symm ▸ ia⟩
      · exact ⟨k, mem_insert_of_mem (mem_singleton_self _),
          (mem_inter.mp (kt.symm ▸ mem : y ∈ F k ∩ U)).1⟩
    exact (id_bound sub hit).trans
      ((card_insert_le i {k}).trans (by rw [card_singleton]))
  refine ⟨a, au, z, tz hz, az, insert a T, insert_subset au tz,
    by rw [card_insert_of_notMem out, three], bound, ?_, ?_⟩
  · have ncontact := (omitAt i hi triple).2
    intro j hj touches y hy
    obtain ⟨fy, yu⟩ := mem_inter.mp hy
    have ji := (mem_active.mp hj).1
    by_contra bad
    have away : y ∈ (U \ T) \ {a} :=
      mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨yu, fun h => bad (mem_insert_of_mem h)⟩,
        fun h => bad (mem_insert.mpr (Or.inl (mem_singleton.mp h)))⟩
    have jr : j ∈ active I F ((U \ T) \ {a}) := mem_active.mpr ⟨ji,y,away,fy⟩
    rcases touches with hit | hit
    · exact disjoint_left.mp sep.2.2 (mem_active.mpr ⟨ji,a,mem_singleton_self a,hit⟩) jr
    · exact ncontact ⟨j, jr, hit⟩
  · intro j hj aj zj
    have sub : ({a,z} : Finset α) ⊆ F j ∩ U :=
      insert_subset (mem_inter.mpr ⟨aj, au⟩) (singleton_subset_iff.mpr (mem_inter.mpr ⟨zj, tz hz⟩))
    have no : (F j ∩ U).card ≠ 3 := by
      intro full
      have js : j ∈ active I F {a} :=
        mem_active.mpr ⟨(mem_active.mp hj).1, a, mem_singleton_self a, aj⟩
      obtain ⟨y, ymem, form⟩ := (omitAt j js full).1
      have zu : z ∈ F j ∩ U := mem_inter.mpr ⟨zj, tz hz⟩
      rw [form] at zu
      rcases mem_insert.mp zu with zy | er
      · exact az ((mem_singleton.mp ymem).symm.trans zy.symm)
      · exact notMem_erase _ _ er
    apply (eq_of_subset_of_card_le sub ?_).symm
    rw [card_pair az]
    have upper := small j hj
    omega

end Singleton
end CriticalJoin.Terminal
