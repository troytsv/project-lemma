import ExhaustUnique
import HalvingHosts
import HalvingRelabel
namespace Design16.Halving
open Finset

private theorem listed (K : Family) (m n : Nat) (h : (m,n) ∈ allowedPairs) (hk : K ⊆ hostOf m n) :
    ¬ (∀ t : Block, t.card = 3 → countAcross K t = 5) := by
  simp only [allowedPairs,List.mem_cons,List.mem_nil_iff,or_false,Prod.mk.injEq] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact noHalf0 K (hk)
  · exact noHalf0 K (by simpa [hostOf, Finset.union_comm] using hk)
  · exact noHalf1 K (hk)
  · exact noHalf1 K (by simpa [hostOf, Finset.union_comm] using hk)
  · exact noHalf2 K (hk)
  · exact noHalf2 K (by simpa [hostOf, Finset.union_comm] using hk)
  · exact noHalf3 K (hk)
  · exact noHalf3 K (by simpa [hostOf, Finset.union_comm] using hk)
  · exact noHalf4 K (hk)
  · exact noHalf4 K (by simpa [hostOf, Finset.union_comm] using hk)
  · exact noHalf5 K (hk)
  · exact noHalf5 K (by simpa [hostOf, Finset.union_comm] using hk)
  · exact noHalf6 K (hk)
  · exact noHalf6 K (by simpa [hostOf, Finset.union_comm] using hk)
  · exact noHalf7 K (hk)
  · exact noHalf7 K (by simpa [hostOf, Finset.union_comm] using hk)
  · exact noHalf8 K (hk)
  · exact noHalf8 K (by simpa [hostOf, Finset.union_comm] using hk)
  · exact noHalf9 K (hk)
  · exact noHalf9 K (by simpa [hostOf, Finset.union_comm] using hk)
  · exact noHalf10 K (hk)
  · exact noHalf10 K (by simpa [hostOf, Finset.union_comm] using hk)
  · exact noHalf11 K (hk)
  · exact noHalf11 K (by simpa [hostOf, Finset.union_comm] using hk)

theorem invariant_carrier (H : Family) (hg : Invariant H) (hh : Index 10 H) :
    ∃ m n : Nat, (m,n) ∈ allowedPairs ∧ H = hostOf m n := by
  obtain ⟨r,hr,s,hs,_,unionEq,code⟩ := carrier_rows testMasks rows verifiedRows noDuplicates orbitPopulation actualTriples hg hh
  have distinct : r.seed.val ≠ s.seed.val := by
    intro eq
    have e : rowOrbit r = rowOrbit s := by simp [rowOrbit,eq]
    have count := indexTenCard hh
    rw [unionEq,e,union_self,rowCard (verifiedRows s hs) ((List.nodup_flatMap.mp noDuplicates).1 s hs)] at count
    omega
  have hr' : key r ∈ carrierKeys := carrierKeys_eq ▸ List.mem_map_of_mem hr
  have hs' : key s ∈ carrierKeys := carrierKeys_eq ▸ List.mem_map_of_mem hs
  have entry := checkedKeys 900544270 allowedPairs carrierKeys testedPairs hr' hs' distinct (code.trans targetCode)
  exact ⟨r.seed.val,s.seed.val,entry,unionEq⟩

theorem nonhalving_invariant (H K : Family) (hg : Invariant H) (hh : Index 10 H) (hk : K ⊆ H) :
    ¬ (∀ t : Block, t.card = 3 → countAcross K t = 5) := by
  obtain ⟨m,n,hm,rfl⟩ := invariant_carrier H hg hh
  exact listed K m n hm hk

theorem nonhalving_relabelled (labels : Equiv.Perm Point) (H K : Family)
    (hg : Invariant (relabel labels H)) (hh : Index 10 H) (hk : K ⊆ H) :
    ¬ (∀ t : Block, t.card = 3 → countAcross K t = 5) := by
  intro hhalf
  exact nonhalving_invariant (relabel labels H) (relabel labels K) hg
    (relabel_index labels hh) (relabel_subset labels hk) (relabel_halving labels K hhalf)

end Design16.Halving
#print axioms Design16.Halving.nonhalving_invariant
#print axioms Design16.Halving.nonhalving_relabelled
