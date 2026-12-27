import Flex

namespace Interval
open JournalSix
variable {a c i : Nat}

set_option maxHeartbeats 650000 in
theorem midSound (r : Region a c) (oa : a%2=1) (oc : c%2=1)
    (small : i+1<c) (oi : i%2=1) :
    Sound a c (midPairs a c i) := by
  unfold Region at r
  constructor
  · intro x y h
    unfold midPairs Adj at h
    omega
  · intro x y j t h k
    unfold midPairs Adj at h k
    rcases h with h|h
    · unfold Gone D
      rcases k with k|k|k|k|k|k <;> omega
    rcases k with k|k
    · have v : (a<x ∧ x<y ∧ y<a+c-1) ∨ (2*a<x ∧ x<y ∧ y<3*a-1) ∨ (3*a<x ∧ x<y) := by omega
      clear h
      unfold Gone D
      rcases v with v|v|v <;> omega
    apply nextPair (by omega) (by omega)
    rcases h with h|h|h|h|h <;> rcases k with k|k|k|k|k <;> omega

theorem narrow (r : Region a c) (oa : a%2=1) (oc : c%2=1)
    (hi : c+i≤a) (oi : i%2=1) (small : i+1<c) :
    first a c i (3*a) ∧ Wins a c .B (cut a c (first a c i) (3*a)) := by
  have s := midSound r oa oc small oi
  have f := field r hi
  have t := r
  unfold Region at t
  have form : ∀ z, cut a c (first a c i) (3*a) z ↔ (z=0 ∨ ports a c i z) ∧ z≠3*a := by
    intro z
    unfold cut
    rw [f]
    unfold ports D
    omega
  refine ⟨(f _).mpr (by unfold ports; omega), ?_⟩
  refine balanced (n:=4*a) r s ?_ ((form _).mpr ⟨.inl rfl,by omega⟩) (outer a c) ?_ ?_ ?_ ?_ ?_
  · intro z hz
    rw [form] at hz
    unfold ports at hz
    omega
  · intro z hz nz
    rw [form] at hz
    unfold ports at hz
    by_cases w : outer a c z
    · exact .inl w
    unfold outer at w
    right
    by_cases h : z=2*a ∨ z=3*a-1
    · exact ⟨2*a,3*a-1,.inl ⟨rfl,rfl⟩,h⟩
    have u : (a+1≤z ∧ z<a+i) ∨ (a+i+1≤z ∧ z<a+c-1) ∨
        (2*a+1≤z ∧ z<2*a+i) ∨ (3*a+i+1-c≤z ∧ z<3*a-1) ∨
        (3*a+1≤z ∧ z<3*a+i) := by omega
    rcases u with v|v|v|v|v
    · exact extend (fun _ _ e => .inr (.inl e)) (block v (by omega))
    · exact extend (fun _ _ e => .inr (.inr (.inl e))) (block v (by omega))
    · exact extend (fun _ _ e => .inr (.inr (.inr (.inl e)))) (block v (by omega))
    · exact extend (fun _ _ e => .inr (.inr (.inr (.inr (.inl e))))) (block v (by omega))
    · exact extend (fun _ _ e => .inr (.inr (.inr (.inr (.inr e))))) (block v (by omega))
  · intro x y h
    rw [form,form]
    unfold midPairs Adj at h
    unfold ports
    omega
  · intro z h
    rw [form]
    unfold outer at h
    unfold ports
    omega
  · intro x y h z e
    unfold Gone D
    unfold midPairs Adj at h
    unfold outer at e
    omega
  · intro Q sub hz kept wild u h _
    have m : ∀ z, Q z → z=0 ∨ ports a c i z := fun z v => ((form z).mp (sub z v)).1
    rcases h with ha|b
    · subst u
      have b : a+c-1≤a+c-1 ∧ a+c-1<2*a-c+1 := by omega
      exact ⟨a+c-1,⟨wild _ (.inr b),by unfold D; omega⟩,by omega,
        leave r oa oc oi small b m hz kept wild⟩
    refine ⟨a,⟨wild _ (.inl rfl),by unfold D; omega⟩,by omega,?_⟩
    rw [swapped]
    exact leave r oa oc oi small b m hz kept wild

end Interval

