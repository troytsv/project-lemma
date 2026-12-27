import SpecSix

namespace Interval
open JournalSix

/-- Every winning opening, as a property of the original positive move. -/
def forecast (a c x : Nat) : Prop :=
  (a%2=1 ∧ c%2=1 ∧ a ≤ x ∧ x+c ≤ 2*a ∧ x%2=1) ∨
  (c=6 ∧ ((a%2=1 ∧ x+8=11*a) ∨ (a%2=0 ∧ x+26=16*a))) ∨
  (c%2=0 ∧ 8≤c ∧ a%2=0 ∧ (x+4*c+1=15*a ∨ x+4*c+2=16*a)) ∨
  (c%2=0 ∧ 10≤c ∧ a%2=1 ∧ 15*a≤x+2*c+2 ∧ x+c+6≤15*a ∧ x%2=1)

def classification : Prop :=
  ∀ a c : Nat, 0<c → c<a → 4*c≤a+3 → ∀ x, opening a c x ↔ forecast a c x

def winner (a c : Nat) : Prop :=
  (c%2=1 ∧ a%2=1) ∨ c=6 ∨ (c=8 ∧ a%2=0) ∨ (10≤c ∧ c%2=0)

theorem nonempty {a c : Nat} (hc : 0<c) (h : c<a) :
    (∃ x, forecast a c x) ↔ winner a c := by
  unfold winner forecast
  constructor
  · rintro ⟨x,hx⟩
    omega
  · rintro (h1|h1|h1|h1)
    · exact ⟨a,by omega⟩
    · by_cases ha : a%2=1
      · exact ⟨11*a-8, by omega⟩
      · exact ⟨16*a-26, by omega⟩
    · exact ⟨15*a-4*c-1, by omega⟩
    · by_cases ha : a%2=1
      · exact ⟨15*a-2*c-2, by omega⟩
      · exact ⟨15*a-4*c-1, by omega⟩

theorem resultOfList {a c : Nat} (hc : 0<c) (h : c<a)
    (law : ∀ x, opening a c x ↔ forecast a c x) :
    Wins a c .A (S a c) ↔ winner a c := by
  rw [← nonempty hc h]
  constructor
  · intro w
    cases w with
    | choose x hx nz v => exact ⟨x,(law x).mp ⟨hx,nz,v⟩⟩
  · rintro ⟨x,m⟩
    obtain ⟨hx,nz,v⟩ := (law x).mpr m
    exact .choose x hx nz v

end Interval
