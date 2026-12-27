import ReadPeak
import WBayWin

namespace CheckEven
open JournalSix Interval EvenCut
variable {a c : Nat}

theorem tests (s : Size a c) : Guards a c ∧ Tests a c := by
  have f := Current.Fan.five s
  exact ⟨Isle.guards s, f.columns, f.fanX, f.fanL, f.fanW, f.fanE,
    Current.Hook.hook s, Current.Cove.ridge s, Current.Cove.notch s,
    Current.Wide.Peak.last s, Current.Wide.Bay.late s⟩

theorem exactTwo (s : Size a c) (x : Nat) :
    opening a c x ↔ x+4*c+1=15*a ∨ x+4*c+2=16*a := by
  obtain ⟨g,t⟩ := tests s
  rw [EvenCut.complete s g t,forecast]
  have := s.offset;have := s.aEven;have := s.cEven;omega

theorem raw : ∀ a c : Nat, 8≤c → 4*c≤a+2 → a%2=0 → c%2=0 →
    ∀ x, 
       ((0<x ∧ (∃ L : List Nat, L.sum=x ∧ ∀ g∈L, a≤g ∧ g≤2*a-c) ∧
       Physical.Lost a c (fun y=> (0<y ∧ Physical.Sum a c y) ∧ (y<x ∨
         ¬∃ M : List Nat, M.sum=y-x ∧ ∀ d∈M, a≤d ∧ d≤2*a-c))) ↔
       x+4*c+1=15*a ∨ x+4*c+2=16*a) := by
  intro a c lo w ea ec x
  rw [←and_assoc]
  exact (Physical.equiv (by omega)).symm.trans (exactTwo ⟨lo,w,ea,ec⟩ x)
#print axioms tests
#print axioms exactTwo
#print axioms raw
end CheckEven
