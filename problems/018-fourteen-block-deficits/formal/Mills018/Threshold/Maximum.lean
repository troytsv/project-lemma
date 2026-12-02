module

public import Mills018.Threshold.Physical
public import Mills018.Threshold.Profile

@[expose] public section
open Finset L14
namespace Mills018.Threshold

theorem Near.barker (z : Near) :
    ∃ e : Equiv.Perm (Fin 14), ∀ p ∈ witness, e.finsetCongr p ∈ z.s := by
  have hf := z.eleven
  obtain ⟨oc,bc,gc⟩ := z.shape_counts hf
  exact rounded_copy z z.good z.bad z.outside (by rw [union_comm,z.unionBadGood])
    z.disjointBadGood.symm gc bc (z.profile_high hf).1 oc (fun _ h => z.mem_outside.mp h)
    (fun i h => by
      rw [z.mem_outside] at h
      push Not at h
      exact h)
    (fun _ h => (z.outside_degree_bad hf h).1)
    (fun p hp _ h => (z.outside_degree_bad hf h).2 p hp)
    (fun _ hp => z.clean_outside hf hp) (fun _ hp _ hq hn => z.clean_inter hf hp hq hn)

/-- A single relabeling embeds all fourteen Barker patterns in the given support. -/
theorem density_copy_111 {k v : ℕ} (s : Finset Edge) (n : Edge → ℕ)
    (hv : 2 ≤ v) (hi : Intersecting s) (mass : (∑ p ∈ s, n p) = v)
    (cap : ∀ i : Fin 14, (∑ p ∈ s, if i ∈ p then n p else 0) ≤ k)
    (ratio : 364*k ≤ 111*v) :
    ∃ e : Equiv.Perm (Fin 14), ∀ p ∈ witness, e.finsetCongr p ∈ s := by
  obtain ⟨z,sub⟩ := sparse_counts s n hv hi mass cap ratio
  obtain ⟨e,copy⟩ := z.barker
  exact ⟨e,fun p hp => sub (copy p hp)⟩

/-- Explicit physical exclusion above ratio 364/111, endpoints included. -/
theorem near_upper_111 {k v : ℕ} (hv : 2 ≤ v) (h : Admits k v) (ratio : 364*k ≤ 111*v) :
    v ≤ target k := by
  obtain ⟨s,n,z,hi,mass,cap,sub⟩ := sparse_test hv h ratio
  obtain ⟨e,copy⟩ := z.barker
  have cost := Mills018.transported_price s n k hi cap e (fun p hp => sub (copy p hp))
  rw [mass] at cost
  exact price_ceiling cost

/-- A single relabeling embeds all fourteen Barker patterns in the given support. -/
theorem density_copy {k v : ℕ} (s : Finset Edge) (n : Edge → ℕ)
    (hv : 2 ≤ v) (hi : Intersecting s) (mass : (∑ p ∈ s, n p) = v)
    (cap : ∀ i : Fin 14, (∑ p ∈ s, if i ∈ p then n p else 0) ≤ k)
    (ratio : 1171*k ≤ 357*v) :
    ∃ e : Equiv.Perm (Fin 14), ∀ p ∈ witness, e.finsetCongr p ∈ s := by
  apply density_copy_111 s n hv hi mass cap
  omega

/-- Explicit physical exclusion above ratio 1171/357, endpoints included. -/
theorem stronger_near_upper {k v : ℕ} (hv : 2 ≤ v) (h : Admits k v) (ratio : 1171*k ≤ 357*v) :
    v ≤ target k := by
  apply near_upper_111 hv h
  omega

/-- The earlier physical ratio remains a sufficient condition. -/
theorem near_upper {k v : ℕ} (hv : 2 ≤ v) (h : Admits k v) (ratio : 1724*k ≤ 525*v) :
    v ≤ target k := by
  apply stronger_near_upper hv h
  omega

/-- Any covering exceeding the claimed order is at the fractional floor in an
exceptional class, and its capacity is bounded in terms of the fractional remainder. -/
theorem failure_conditions {k v : ℕ} (hk : 6 ≤ k) (h : Admits k v) (bad : target k < v) :
    v = 23*k/7 ∧ k%21 ∈ exceptional ∧ k<75*(23*k%7) := by
  have hv : 2 ≤ v := by unfold target at bad; split_ifs at bad <;> omega
  have far : 525*v < 1724*k := lt_of_not_ge (fun hr => (not_le.mpr bad) (near_upper hv h hr))
  unfold target at bad
  split_ifs at bad with he
  · exact ⟨by omega,he,by omega⟩
  · omega

/-- At every capacity at least 364 the formula gives the greatest attainable order. -/
theorem maximum_at {k : ℕ} (hk : 364 ≤ k) :
    IsGreatest {v : ℕ | Admits k v} (target k) := by
  refine ⟨Seeds.attainable k (by omega),?_⟩
  intro v hv
  by_contra! bad
  obtain ⟨_,he,hk'⟩ := failure_conditions (by omega) hv bad
  simp only [exceptional,mem_insert,mem_singleton] at he
  rcases he with h|h|h|h|h|h|h|h|h <;> omega

end Mills018.Threshold
