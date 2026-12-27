import Pairs

namespace Interval
open JournalSix
variable {a c i : Nat}

/-- The two generator runs, the middle row and the top row. -/
def ports (a c i z : Nat) : Prop :=
  (a≤z ∧ z<a+i) ∨ (a+i+1≤z ∧ z<2*a-c+1) ∨
  (2*a≤z ∧ z<2*a+i) ∨ (3*a+i+1-c≤z ∧ z<3*a+i)

def first (a c i : Nat) : Board := cut a c (S a c) (a+i)

theorem field (r : Region a c) (hi : c+i≤a) (z : Nat) :
    first a c i z ↔ z=0 ∨ ports a c i z := by
  unfold first cut D ports
  rw [member r]
  unfold Region at r
  omega

theorem nextPair {x y j t : Nat} (h : y=x+1) (u : t=j+1)
    (b : t≠x ∧ t≠x+2 ∧ t≠x+a ∧ t+c≠x+2*a+2 ∧ t≠x+2*a) :
    Gone a c x y j ↔ Gone a c x y t := by
  unfold Gone D
  omega

def pairsEven (a c i : Nat) (x y : Nat) : Prop :=
  Adj a (a+i) x y ∨ Adj (a+i+1) (2*a-c+1) x y ∨
  Adj (2*a) (2*a+i) x y ∨ Adj (3*a+i+1-c) (3*a+i) x y

theorem safeEven (r : Region a c) (oa : a%2=1) (oc : c%2=1)
    (hi : c+i≤a) (e : i%2=0) : Sound a c (pairsEven a c i) := by
  unfold Region at r
  constructor
  · intro x y h
    unfold pairsEven Adj at h
    omega
  · intro x y j t h k
    unfold pairsEven Adj at h k
    apply nextPair (by omega) (by omega)
    rcases h with h|h|h|h <;> rcases k with k|k|k|k <;> omega

theorem evenWin (r : Region a c) (oa : a%2=1) (oc : c%2=1)
    (hi : c+i≤a) (e : i%2=0) : opening a c (a+i) := by
  have s := safeEven r oa oc hi e
  have f := field r hi
  have h := r
  unfold Region at h
  refine ⟨(member r _).mpr (by omega), by omega, ?_⟩
  rw [del r]
  change Wins _ _ _ (first a c i)
  refine paired (n:=4*a) r s ?_ ((f _).mpr (.inl rfl)) ?_ ?_
  · intro z hz
    rw [f] at hz
    unfold ports at hz
    omega
  · intro z hz nz
    rw [f] at hz
    rcases hz with hz|⟨l,t⟩|⟨l,t⟩|⟨l,t⟩|⟨l,t⟩
    · contradiction
    · exact extend (fun _ _ h => .inl h) (block ⟨l,t⟩ (by omega))
    · exact extend (fun _ _ h => .inr (.inl h)) (block ⟨l,t⟩ (by omega))
    · exact extend (fun _ _ h => .inr (.inr (.inl h))) (block ⟨l,t⟩ (by omega))
    · exact extend (fun _ _ h => .inr (.inr (.inr h))) (block ⟨l,t⟩ (by omega))
  · intro x y g
    rw [f,f]
    unfold pairsEven Adj at g
    unfold ports
    omega

end Interval
