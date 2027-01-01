import PaperLib.Combinatorics.SetFamily.CriticalCover
import LeanPlayground.CoverFree.Basic

namespace CriticalJoin

open Finset

variable {α : Type*} [DecidableEq α] {H : Finset (Finset α)} {V : Finset α}

/-- Each edge crossing a cut is itself a member of the family. -/
theorem cut (hc : (H.pairGraphOn V).Connected) : CoverFree.Connected H V := by
  intro T hsub hne hproper
  obtain ⟨x, hx⟩ := hne
  by_contra hmiss
  have stay : ∀ {p q : V}, (H.pairGraphOn V).Walk p q → p.1 ∈ T → q.1 ∈ T := by
    intro p q path
    induction path with
    | nil => exact fun h => h
    | @cons u v w huv _ ih =>
      intro hu
      apply ih
      by_contra hv
      have hp := ((pairGraphOn_adj H V u v).mp huv).2
      exact hmiss ⟨_, hp, ⟨u.1, mem_inter.mpr ⟨mem_insert_self _ _, hu⟩⟩,
        ⟨v.1, mem_inter.mpr ⟨mem_insert_of_mem (mem_singleton_self _),
          mem_sdiff.mpr ⟨v.2, hv⟩⟩⟩⟩
  apply hproper
  apply Finset.Subset.antisymm hsub
  intro y hy
  obtain ⟨path⟩ := hc ⟨x, hsub hx⟩ ⟨y, hy⟩
  exact stay path hx

end CriticalJoin
