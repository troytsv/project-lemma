import ReadEven
import ReadGrowing
import ReadCoast
import BothOdd

namespace CheckLarge
open JournalSix Interval
variable {a c : Nat}

theorem law (lo:10≤c) (w:4*c≤a+3) (x:Nat) :
    opening a c x ↔ forecast a c x := by
  by_cases oa:a%2=1
  · by_cases ec:c%2=0
    · exact CheckGrowing.law ⟨lo,by omega,ec,oa⟩ x
    exact oddLaw (by unfold Region;omega) oa (by omega) x
  by_cases ec:c%2=0
  · have h:EvenCut.Size a c:=⟨by omega,by omega,by omega,ec⟩
    obtain ⟨g,t⟩:=CheckEven.tests h
    exact EvenCut.complete h g t x
  exact iff_of_false (CheckCoast.blocked (by omega) (by omega) (by omega) (by omega) x)
    (by unfold forecast;omega)

theorem winner (lo:10≤c) (w:4*c≤a+3) :
    (Wins a c .A (S a c) ↔ c%2=0 ∨ a%2=1) ∧
    (Wins a c .B (S a c) ↔ c%2=1 ∧ a%2=0) := by
  have first:=resultOfList (by omega) (by omega) (law lo w)
  unfold Interval.winner at first
  refine ⟨first.trans (by omega),?_,fun ⟨h,e⟩=>CheckCoast.second (by omega) (by omega) e h⟩
  intro f
  have b : ¬Wins a c .A (S a c) := exclusive f
  have :=mt first.mpr b
  omega

theorem raw : ∀ a c : Nat, 10≤c → 4*c≤a+3 → ∀ x,
    (0<x ∧ (∃ L : List Nat, L.sum=x ∧ ∀ g∈L, a≤g ∧ g≤2*a-c) ∧
       Physical.Lost a c (fun y=> (0<y ∧ Physical.Sum a c y) ∧ (y<x ∨
         ¬∃ M : List Nat, M.sum=y-x ∧ ∀ d∈M, a≤d ∧ d≤2*a-c))) ↔
    (c%2=1 ∧ a%2=1 ∧ a≤x ∧ x≤2*a-c ∧ x%2=1) ∨
    (c%2=0 ∧ a%2=0 ∧ (x=15*a-4*c-1 ∨ x=16*a-4*c-2)) ∨
    (c%2=0 ∧ a%2=1 ∧ ∃ j, j+1<c/2 ∧ x=15*a-2*c-2+2*j) := by
  intro a c lo w x
  rw [←and_assoc]
  apply Iff.trans (Physical.equiv (by omega : c<a)).symm
  rw [law lo w,forecast]
  constructor
  · rintro (h|h|h|h)
    · exact .inl (by omega)
    · omega
    · exact .inr (.inl (by omega))
    exact .inr (.inr ⟨by omega,by omega,(x+2*c+2-15*a)/2,by omega,by omega⟩)
  rintro (h|h|⟨_,_,j,u,z⟩) <;> omega

#print axioms law
#print axioms raw
#print axioms winner
end CheckLarge
