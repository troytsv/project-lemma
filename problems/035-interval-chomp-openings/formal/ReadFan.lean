import CFanFive
import IGuards

namespace CheckFan
open JournalSix Interval EvenCut
open Current.Fan

/-- Least winning move in the poisoned convention. -/
theorem firstWin {a c : Nat} (s : Size a c) :
    opening a c (15*a-4*c-1) ∧ (∀ x, opening a c x → 15*a-4*c-1≤x) := by
  have := s.offset; have := s.wide
  have f := five s
  constructor
  · rw [Isle.reduceFinal s]
    exact ⟨c-4,by omega,.inl (by omega),f.columns⟩
  intro x win
  obtain ⟨j,b,t⟩ := (Isle.reduceFinal s).mp win
  apply Classical.byContradiction
  intro e
  exact f.fanX j (by omega) t.2

/-- List sums and literal deletion on the positive integers. -/
theorem raw : ∀ a c : Nat, 8≤c → 4*c≤a+2 → a%2=0 → c%2=0 →
    (∀ x, x≤15*a-4*c-1 →
       ((0<x ∧ (∃ L : List Nat, L.sum=x ∧ ∀ g∈L, a≤g ∧ g≤2*a-c) ∧
       Physical.Lost a c (fun y=> (0<y ∧ Physical.Sum a c y) ∧ (y<x ∨
         ¬∃ M : List Nat, M.sum=y-x ∧ ∀ d∈M, a≤d ∧ d≤2*a-c))) ↔ x+4*c+1=15*a)) ∧
    Wins a c .A (S a c) := by
  intro a c lo w ea ep
  obtain ⟨z,k⟩ := firstWin (a:=a) (c:=c) ⟨lo,w,ea,ep⟩
  refine ⟨?_,.choose _ z.1 z.2.1 z.2.2⟩
  intro x hi
  rw [←and_assoc]
  change Physical.start a c x ↔ _
  rw [←Physical.equiv (by omega)]
  constructor
  · intro h
    have := k x h
    omega
  intro e
  rwa [show x=15*a-4*c-1 by omega]

theorem unbounded : ∀ c : Nat, 8≤c → c%2=0 →
    ∀ N, ∃ a, N≤a ∧ c<a ∧ a%2=0 ∧ Wins a c .A (S a c) := by
  intro c h e N
  exact ⟨4*c+2*N,by omega,by omega,by omega,(raw _ _ h (by omega) (by omega) e).2⟩

#print axioms firstWin
#print axioms raw
#print axioms unbounded
end CheckFan

