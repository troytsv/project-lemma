import ReadCove
import WPeakWin
namespace CheckPeak
open JournalSix Interval EvenCut

theorem second {a c : Nat} (s : Size a c) : opening a c (16*a-4*c-2) := by
  have := s.offset;have := s.wide
  rw [Isle.reduceFinal s]
  exact ⟨a+c-5,by omega,.inr (by omega),Current.Wide.Peak.last s⟩

theorem through {a c x : Nat} (s : Size a c) (m : x≤16*a-4*c-2) :
    opening a c x ↔ x+4*c+1=15*a ∨ x+4*c+2=16*a := by
  have := s.offset;have := s.wide
  constructor
  · intro u;have := CheckCove.four s u;omega
  rintro (u|u)
  · rw [show x=15*a-4*c-1 by omega]
    exact (CheckFan.firstWin s).1
  rw [show x=16*a-4*c-2 by omega]
  exact second s

theorem raw : ∀ a c : Nat, 8≤c → 4*c≤a+2 → a%2=0 → c%2=0 →
    ∀ x, x≤16*a-4*c-2 →
       ((0<x ∧ (∃ L : List Nat, L.sum=x ∧ ∀ g∈L, a≤g ∧ g≤2*a-c) ∧
       Physical.Lost a c (fun y=> (0<y ∧ Physical.Sum a c y) ∧ (y<x ∨
         ¬∃ M : List Nat, M.sum=y-x ∧ ∀ d∈M, a≤d ∧ d≤2*a-c))) ↔
       x+4*c+1=15*a ∨ x+4*c+2=16*a) := by
  intro a c lo w ea ec x m
  rw [←and_assoc]
  exact (Physical.equiv (by omega)).symm.trans (through ⟨lo,w,ea,ec⟩ m)
#print axioms second
#print axioms through
#print axioms raw
end CheckPeak

