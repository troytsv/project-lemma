import ExhaustFinal
import IsoHosts
namespace Design16.Halving

private theorem listedIso (m n : Nat) (h : (m,n) ∈ allowedPairs) :
    ∃ e : Equiv.Perm Point, relabel e (hostOf 33341 33847) = hostOf m n := by
  simp only [allowedPairs,List.mem_cons,List.mem_nil_iff,or_false,Prod.mk.injEq] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact hostIso0
  · simpa [hostOf,Finset.union_comm] using hostIso0
  · exact hostIso1
  · simpa [hostOf,Finset.union_comm] using hostIso1
  · exact hostIso2
  · simpa [hostOf,Finset.union_comm] using hostIso2
  · exact hostIso3
  · simpa [hostOf,Finset.union_comm] using hostIso3
  · exact hostIso4
  · simpa [hostOf,Finset.union_comm] using hostIso4
  · exact hostIso5
  · simpa [hostOf,Finset.union_comm] using hostIso5
  · exact hostIso6
  · simpa [hostOf,Finset.union_comm] using hostIso6
  · exact hostIso7
  · simpa [hostOf,Finset.union_comm] using hostIso7
  · exact hostIso8
  · simpa [hostOf,Finset.union_comm] using hostIso8
  · exact hostIso9
  · simpa [hostOf,Finset.union_comm] using hostIso9
  · exact hostIso10
  · simpa [hostOf,Finset.union_comm] using hostIso10
  · exact hostIso11
  · simpa [hostOf,Finset.union_comm] using hostIso11

theorem invariant_class (H : Family) (hg : Invariant H) (hh : Index 10 H) :
    ∃ e : Equiv.Perm Point, relabel e (hostOf 33341 33847) = H := by
  obtain ⟨m,n,hp,rfl⟩ := invariant_carrier H hg hh
  exact listedIso m n hp

end Design16.Halving
#print axioms Design16.Halving.invariant_class
