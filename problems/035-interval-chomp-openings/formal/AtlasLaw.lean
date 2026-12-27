import Atlas
namespace Interval.Atlas
open JournalSix

theorem winnerRule (c a:Nat) :
    winner a c ↔
    (if c%2=1 then a%2=1 else c=6 ∨ (c=8 ∧ a%2=0) ∨ 10≤c) := by
  unfold winner;split <;> omega

theorem openingRule (a c x:Nat) (h : c<a) :
    forecast a c x ↔
     (c%2=1 ∧ a%2=1 ∧ a≤x ∧ x≤2*a-c ∧ x%2=1) ∨
     (c=6 ∧ ((a%2=1 ∧ x=11*a-8) ∨ (a%2=0 ∧ x=16*a-26))) ∨
     (c%2=0 ∧ 8≤c ∧ a%2=0 ∧ (x=15*a-4*c-1 ∨ x=16*a-4*c-2)) ∨
     (c%2=0 ∧ 10≤c ∧ a%2=1 ∧ ∃ j, j+1<c/2 ∧ x=15*a-2*c-2+2*j) := by
  unfold forecast
  constructor
  · rintro (u|u|u|u)
    · exact .inl (by omega)
    · exact .inr (.inl (by omega))
    · exact .inr (.inr (.inl (by omega)))
    exact .inr (.inr (.inr ⟨by omega,by omega,by omega,
      (x+2*c+2-15*a)/2,by omega,by omega⟩))
  rintro (u|u|u|⟨_,_,_,j,_,_⟩)
  · exact .inl (by omega)
  · exact .inr (.inl (by omega))
  · exact .inr (.inr (.inl (by omega)))
  exact .inr (.inr (.inr (by omega)))

theorem allMoves (law : classification) (a c : Nat) (p : 0<c) (l : c<a) (w : 4*c≤a+3) :
    (Wins a c .A (S a c) ↔ winner a c) ∧ (Wins a c .B (S a c) ↔ ¬winner a c) ∧
    (menu a c).length=(row a c).2.2 ∧ (menu a c).Nodup ∧
    ∀ x, (opening a c x ↔ Physical.start a c x) ∧ (Physical.start a c x ↔ x∈menu a c) := by
  have e := law a c p l w
  have g : Region a c := by unfold Region;omega
  have v := won g e
  have u := ends p l
  exact ⟨v.1,v.2,u.1,u.2,fun x => ⟨Physical.equiv l,(Physical.equiv l).symm.trans
       ((e x).trans (isRow p l).symm)⟩⟩

/-- This type unfolds the start, the hole, and every summand interval. -/
def Literal : Prop := ∀ a c : Nat, 0<c → c<a → 4*c≤a+3 →
    (Wins a c .A (S a c) ↔ (c%2=1 ∧ a%2=1) ∨ c=6 ∨ (c=8 ∧ a%2=0) ∨
      (c%2=0 ∧ 10≤c)) ∧
    (Wins a c .B (S a c) ↔ (c%2=1 ∧ a%2=0) ∨ c=2 ∨ c=4 ∨ (c=8 ∧ a%2=1)) ∧
    (∀ x,
      (0<x ∧ (∃ L:List Nat,L.sum=x ∧ ∀ g∈L,a≤g ∧ g≤2*a-c) ∧
        Physical.Lost a c (fun y => (0<y ∧ Physical.Sum a c y) ∧
          (y<x ∨ ¬∃ T:List Nat,T.sum=y-x ∧ ∀ h∈T,a≤h ∧ h≤2*a-c))) ↔
     (c%2=1 ∧ a%2=1 ∧ a≤x ∧ x≤2*a-c ∧ x%2=1) ∨
     (c=6 ∧ ((a%2=1 ∧ x=11*a-8) ∨ (a%2=0 ∧ x=16*a-26))) ∨
     (c%2=0 ∧ 8≤c ∧ a%2=0 ∧ (x=15*a-4*c-1 ∨ x=16*a-4*c-2)) ∨
     (c%2=0 ∧ 10≤c ∧ a%2=1 ∧ ∃ j, j+1<c/2 ∧ x=15*a-2*c-2+2*j))

theorem literal (law : classification) : Literal := by
  intro a c p l w
  have z:=allMoves law a c p l w
  refine ⟨z.1.trans (by unfold winner;omega),z.2.1.trans (by unfold winner;omega),?_⟩
  intro x
  rw [←and_assoc]
  exact (Physical.equiv l).symm.trans ((law a c p l w x).trans (openingRule a c x l))

#print axioms openingRule
#print axioms allMoves
#print axioms literal
end Interval.Atlas
