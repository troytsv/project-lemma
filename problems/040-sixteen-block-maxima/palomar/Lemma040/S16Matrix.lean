module

public import Lemma040.S16Best

@[expose] public section

namespace Sparse16
open Finset
set_option autoImplicit false
set_option maxHeartbeats 1600000
variable {α ι : Type} {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

variable [DecidableEq α] [DecidableEq ι]

/-- Sparsify a feasible weighting in its own active constraints.
The starting point need not be optimal. -/
theorem matrix (F : Finset α) (I : Finset ι) (a : ι → α → Nat) (k : K) (u : α → K)
    (hit : ∀ x ∈ F, ∃ i ∈ I, 0 < a i x)
    (hu : ∀ x ∈ F, 0 ≤ u x) (cap : ∀ i ∈ I, load F a u i ≤ k) :
    ∃ v : α → K, (∀ x ∈ F, 0 ≤ v x) ∧ (∀ i ∈ I, load F a v i ≤ k) ∧
      (∑ x ∈ F, u x) ≤ (∑ x ∈ F, v x) ∧
      (∀ x ∈ F, u x = 0 → v x = 0) ∧
      (∀ i ∈ I, load F a u i = k → load F a v i = k) ∧
      (F.filter fun x => 0 < v x).card ≤ (I.filter fun i => load F a v i = k).card := by
  obtain ⟨nn,pos⟩ := columns (K:=K) F I a hit
  have original := pack F I a k u hu cap
  obtain ⟨v,hv,rigid,z,gain⟩ := finish _ _ _ _ cost _ nn pos original
  obtain ⟨sign,bounded,size⟩ := unpack hv rigid
  rw [objective,objective] at gain
  refine ⟨fun x => v (.inl x),sign,bounded,gain,?_,?_,size⟩
  · exact fun x hx => z _ ((mem_left _ _ x).mpr hx)
  · intro i hi h
    exact (slack_zero hv i hi).mp (z _ ((mem_right _ _ i).mpr hi)
      ((slack_zero original i hi).mpr h))

/-- A maximizer among all feasible real or rational competitors, selected
before making any choice among ties at its coordinates. -/
theorem matrix_best (F : Finset α) (I : Finset ι) (a : ι → α → Nat) (k : K)
    (hk : 0 ≤ k) (hit : ∀ x ∈ F, ∃ i ∈ I, 0 < a i x) :
    ∃ v : α → K, (∀ x ∈ F, 0 ≤ v x) ∧ (∀ i ∈ I, load F a v i ≤ k) ∧
      (F.filter fun x => 0 < v x).card ≤ (I.filter fun i => load F a v i = k).card ∧
      ∀ u : α → K, (∀ x ∈ F, 0 ≤ u x) → (∀ i ∈ I, load F a u i ≤ k) →
        (∑ x ∈ F, u x) ≤ (∑ x ∈ F, v x) := by
  obtain ⟨nn,pos⟩ := columns (K:=K) F I a hit
  have init := pack F I a k (fun _ => 0) (fun _ _ => le_rfl) (fun _ _ => by simpa [load] using hk)
  obtain ⟨v,hv,rigid,best⟩ := top _ _ _ k cost nn pos ⟨_,init⟩
  obtain ⟨sign,bounded,size⟩ := unpack hv rigid
  refine ⟨fun x => v (.inl x),sign,bounded,size,?_⟩
  intro u hu cap
  have gain := best _ (pack F I a k u hu cap)
  rw [objective,objective] at gain
  exact gain

omit [DecidableEq ι] in
theorem fill {I : Finset ι} (p : ι → Prop) [DecidablePred p]
    (h : I.card ≤ (I.filter p).card) : ∀ i ∈ I, p i := by
  have eq := eq_of_subset_of_card_le (filter_subset p I) h
  intro i hi
  have hm : i ∈ I.filter p := by rwa [eq]
  exact (mem_filter.mp hm).2

/-- On a square system positive diagonal entries suffice. This names
the rational version with cap 3 and explicit quantification over competitors. -/
theorem square (F : Finset α) (a : α → α → Nat)
    (diag : ∀ x ∈ F, a x x = 3) :
    ∃ v : α → ℚ, (∀ x ∈ F, 0 ≤ v x) ∧
      (∀ i ∈ F, (∑ x ∈ F, (a i x : ℚ) * v x) ≤ 3) ∧
      (∀ u : α → ℚ, (∀ x ∈ F, 0 ≤ u x) →
        (∀ i ∈ F, (∑ x ∈ F, (a i x : ℚ) * u x) ≤ 3) →
        (∑ x ∈ F, u x) ≤ (∑ x ∈ F, v x)) ∧
      ((∀ x ∈ F, 0 < v x) → ∀ i ∈ F, (∑ x ∈ F, (a i x : ℚ) * v x) = 3) := by
  have hit : ∀ x ∈ F, ∃ i ∈ F, 0 < a i x := by
    intro x hx
    exact ⟨x,hx,by rw [diag x hx]; decide⟩
  obtain ⟨v,hv,cap,size,best⟩ := matrix_best F F a (3:ℚ) (by decide) hit
  refine ⟨v,hv,cap,best,?_⟩
  intro pos
  have eq : (F.filter fun x => 0 < v x) = F := by
    ext x
    exact ⟨fun h => (mem_filter.mp h).1,fun hx => mem_filter.mpr ⟨hx,pos x hx⟩⟩
  rw [eq] at size
  exact fill _ size

end Sparse16
