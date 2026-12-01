module
public import Mills018.Seeds
public import Mills018.Stability
public import Mills018.Price

@[expose] public section
open Finset L14
namespace Mills018

private theorem arithmetic_bound {k v : ℕ} (hk : 21 ≤ k)
    (cost : 21*v + 9*((4*k-v)%3) ≤ 69*k) : v ≤ target k := by
  have ub : v ≤ 23*k/7 := by omega
  by_contra! bad
  unfold target at bad
  split_ifs at bad with he
  · have eq : v = 23*k/7 := by omega
    subst v
    simp only [exceptional,mem_insert,mem_singleton] at he
    rcases he with h|h|h|h|h|h|h|h|h <;> omega
  · omega

/-- The modular obstruction survives a simultaneous permutation of all fourteen block labels. -/
private theorem transported_price (s : Finset Edge) (n : Edge → ℕ) (k : ℕ)
    (hi : Intersecting s) (hc : ∀ i : Fin 14, (∑ p ∈ s, if i ∈ p then n p else 0) ≤ k)
    (e : Equiv.Perm (Fin 14)) (copy : ∀ p ∈ witness, e.finsetCongr p ∈ s) :
    21*(∑ p ∈ s,n p)+9*((4*k-(∑ p ∈ s,n p))%3) ≤ 69*k := by
  classical
  let t := s.map e.finsetCongr.symm.toEmbedding
  let m := fun p => n (e.finsetCongr p)
  have tm (p : Edge) : p ∈ t ↔ e.finsetCongr p ∈ s := mem_map_equiv
  have meet (p) (hp : p ∈ t) (q) (hq : q ∈ witness) : (p ∩ q).Nonempty := by
    obtain ⟨x,hx⟩ := hi _ ((tm p).mp hp) _ (copy q hq)
    exact ⟨e.symm x,mem_inter.mpr ⟨mem_map_equiv.mp (mem_inter.mp hx).1,
      mem_map_equiv.mp (mem_inter.mp hx).2⟩⟩
  have cap (i : Fin 14) : (∑ p ∈ t, if i ∈ p then m p else 0) ≤ k := by
    have eq : (∑ p ∈ t, if i ∈ p then m p else 0) =
        ∑ p ∈ s, if e i ∈ p then n p else 0 := by
      simp only [t,sum_map,m,Function.Embedding.coeFn_mk,Equiv.apply_symm_apply]
      apply sum_congr rfl; intro p _
      change (if i ∈ e.symm.finsetCongr p then n p else 0) = _
      simp only [Equiv.finsetCongr_apply,mem_map_equiv,Equiv.symm_symm]
    rw [eq]; exact hc _
  have bound := price_residual t m k meet cap
  simpa only [t,m,sum_map,Function.Embedding.coeFn_mk,Equiv.apply_symm_apply] using bound

/-- The largest order of a pair covering with at most fourteen capacity-k blocks,
for every sufficiently large integer capacity. -/
theorem eventual_max : ∃ K : ℕ, ∀ k : ℕ, K ≤ k →
    IsGreatest {v : ℕ | Admits k v} (target k) := by
  obtain ⟨K,stable⟩ := eventual_copy
  refine ⟨max K 21,?_⟩
  intro k hk
  have hK : K ≤ k := (le_max_left _ _).trans hk
  have h21 : 21 ≤ k := (le_max_right _ _).trans hk
  refine ⟨Seeds.attainable k h21,?_⟩
  intro v cover
  by_contra! bad
  have near : 23*k ≤ 7*v+7 := by
    unfold target at bad; split_ifs at bad <;> omega
  have hv : 2 ≤ v := by omega
  obtain ⟨s,n,hi,hm,hc⟩ := counts_of_cover hv cover
  obtain ⟨e,he⟩ := stable k hK s n hi hc (hm.symm ▸ near)
  have bound := transported_price s n k hi hc e he
  rw [hm] at bound
  exact (not_le.mpr bad) (arithmetic_bound h21 bound)

end Mills018
