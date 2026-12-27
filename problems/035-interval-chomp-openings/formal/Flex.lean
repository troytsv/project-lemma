import Generator

namespace Interval
open JournalSix
variable {a c i k l h z : Nat}

/-- A consecutive interval of odd length with one point k deleted. -/
def hop (l h k x y : Nat) : Prop :=
  l≤x ∧ y<h ∧
    ((x%2=l%2 ∧ y=x+1 ∧ y<k) ∨
     (x%2≠l%2 ∧ y=x+1 ∧ k<x) ∨
     (x%2=l%2 ∧ x+1=k ∧ y=k+1))

theorem hops (b : l≤k ∧ k<h) (odd : l%2≠h%2)
    (e : l≤z ∧ z<h ∧ z≠k) : On (hop l h k) z := by
  by_cases d : (z<k ∧ z%2=l%2) ∨ (k<z ∧ z%2≠l%2)
  · by_cases f : z+1=k
    · exact ⟨z,k+1,by unfold hop; omega,.inl rfl⟩
    exact ⟨z,z+1,by unfold hop; omega,.inl rfl⟩
  by_cases f : k+1=z
  · exact ⟨k-1,z,by unfold hop; omega,.inr rfl⟩
  exact ⟨z-1,z,by unfold hop; omega,.inr rfl⟩

def barePairs (a c i k x y : Nat) : Prop :=
  Adj (a+1) (a+i) x y ∨ Adj (a+i+1) (a+c-1) x y ∨ hop (a+c-1) (2*a-c+1) k x y

theorem bareSound (r : Region a c) (small : i+1<c) (b : a+c-1≤k ∧ k<2*a-c+1) :
    Sound a c (barePairs a c i k) := by
  unfold Region at r
  constructor
  · intro x y h
    unfold barePairs Adj hop at h
    omega
  · intro x y j t h k2
    have bounds : ∀ u v, barePairs a c i k u v → a≤u ∧ u<v ∧ v<2*a := by
      intro u v g
      unfold barePairs Adj hop at g
      omega
    have bx := bounds x y h
    have bj := bounds j t k2
    have clash : (x=j ∨ y=j) ↔ (x=t ∨ y=t) := by
      unfold barePairs Adj hop at h k2
      rcases h with h|h|h <;> rcases k2 with k2|k2|k2 <;> omega
    unfold Gone D
    omega

def outer (a c z : Nat) : Prop := z=a ∨ (a+c-1≤z ∧ z<2*a-c+1)
def midPairs (a c i x y : Nat) : Prop :=
  (x=2*a ∧ y=3*a-1) ∨ Adj (a+1) (a+i) x y ∨
  Adj (a+i+1) (a+c-1) x y ∨ Adj (2*a+1) (2*a+i) x y ∨
  Adj (3*a+i+1-c) (3*a-1) x y ∨ Adj (3*a+1) (3*a+i) x y

theorem leave {Q : Board} (r : Region a c) (oa : a%2=1) (oc : c%2=1)
    (oi : i%2=1) (small : i+1<c) (b : a+c-1≤k ∧ k<2*a-c+1)
    (sub : ∀ z, Q z → z=0 ∨ ports a c i z)
    (zero : Q 0) (pairedQ : Kept Q (midPairs a c i)) (wild : ∀ z, outer a c z → Q z) :
    Wins a c .B (duo a c Q a k) := by
  have s := bareSound r small b
  have rep : ∀ z, duo a c Q a k z ↔ Q z ∧ z<2*a ∧ z≠a ∧ z≠k := by
    intro z
    rw [duo_eq]
    apply and_congr_right
    intro hz
    have d := sub z hz
    unfold Region at r
    unfold ports at d
    unfold Gone D
    omega
  refine paired (n:=2*a) r s (fun z hz => ((rep z).mp hz).2.1) ?_ ?_ ?_
  · apply (rep _).mpr; unfold Region at r; exact ⟨zero,by omega⟩
  · intro z hz nz
    rw [rep] at hz
    have f := sub z hz.1
    unfold ports at f
    have u : (a+1≤z ∧ z<a+i) ∨ (a+i+1≤z ∧ z<a+c-1) ∨
        (a+c-1≤z ∧ z<2*a-c+1 ∧ z≠k) := by
      unfold Region at r
      omega
    rcases u with t|t|t
    · exact extend (fun _ _ v => .inl v) (block t (by omega))
    · exact extend (fun _ _ v => .inr (.inl v)) (block t (by omega))
    · exact extend (fun _ _ v => .inr (.inr v)) (hops b (by omega) t)
  · intro x y k0
    rw [rep,rep]
    unfold Region at r
    rcases k0 with f|f|f
    · have e := pairedQ x y (.inr (.inl f))
      unfold Adj at f
      exact and_congr e (by omega)
    · have e := pairedQ x y (.inr (.inr (.inl f)))
      unfold Adj at f
      exact and_congr e (by omega)
    · unfold hop at f
      have u := wild x (by unfold outer; omega)
      have v := wild y (by unfold outer; omega)
      exact and_congr (iff_of_true u v) (by omega)

end Interval
