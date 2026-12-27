import Generator

namespace Interval
open JournalSix
variable {a c i : Nat}

def widePairs (a c i x y : Nat) : Prop :=
  (x=a ∧ y=a+i+1) ∨ Adj (a+1) (a+i) x y ∨
  Adj (a+i+2) (2*a-c+1) x y ∨ Adj (2*a+1) (2*a+i) x y

theorem wideSound (r : Region a c) (oa : a%2=1) (oc : c%2=1)
    (hi : c+i≤a) (oi : i%2=1) :
    Sound a c (widePairs a c i) := by
  unfold Region at r
  constructor
  · intro x y h
    unfold widePairs Adj at h
    omega
  · intro x y j t h k
    unfold widePairs Adj at h k
    rcases h with h|h
    · unfold Gone D
      rcases k with k|k|k|k <;> omega
    rcases k with k|k
    · unfold Gone D
      rcases h with h|h|h <;> omega
    apply nextPair (by omega) (by omega)
    rcases h with h|h|h <;> rcases k with k|k|k <;> omega

theorem wide (r : Region a c) (oa : a%2=1) (oc : c%2=1)
    (hi : c+i≤a) (oi : i%2=1) (big : c≤i) :
    first a c i (2*a) ∧ Wins a c .B (cut a c (first a c i) (2*a)) := by
  have s := wideSound r oa oc hi oi
  have f := field r hi
  unfold Region at r
  have form : ∀ z, cut a c (first a c i) (2*a) z ↔
      z=0 ∨ (a≤z ∧ z<a+i) ∨ (a+i+1≤z ∧ z<2*a-c+1) ∨ (2*a+1≤z ∧ z<2*a+i) := by
    intro z
    unfold cut
    rw [f]
    unfold ports D
    omega
  refine ⟨(f _).mpr (by unfold ports; omega), ?_⟩
  refine paired (n:=3*a) r s ?_ ((form _).mpr (.inl rfl)) ?_ ?_
  · intro z hz
    rw [form] at hz
    omega
  · intro z hz nz
    rw [form] at hz
    by_cases h : z=a ∨ z=a+i+1
    · exact ⟨a,a+i+1,.inl ⟨rfl,rfl⟩,h⟩
    rcases hz with hz|hz|hz|hz
    · contradiction
    · exact extend (R:=Adj (a+1) (a+i)) (fun _ _ u => .inr (.inl u))
        (block (by omega) (by omega))
    · exact extend (R:=Adj (a+i+2) (2*a-c+1)) (fun _ _ u => .inr (.inr (.inl u)))
        (block (by omega) (by omega))
    · exact extend (fun _ _ u => .inr (.inr (.inr u))) (block hz (by omega))
  · intro x y h
    rw [form,form]
    unfold widePairs Adj at h
    omega

end Interval
