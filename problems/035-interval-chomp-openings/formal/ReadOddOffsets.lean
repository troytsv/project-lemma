import ReadCoast
import Tiny123
import TinyFive
import TinyFiveSeven
import TinyNine
import ReadTotal

namespace CheckOddOffsets
open JournalSix Interval
variable {a c : Nat}

theorem blocked (lt : c<a) (o : c%2=1) (e : a%2=0) (s : 4*c≤a+3 ∨ (11≤c ∧ 4*c≤a+4))
    (x : Nat) : ¬opening a c x := by
  by_cases k : c≤3
  · rw [tiny123 a c (by omega) lt (by omega) k]; unfold forecast; omega
  rcases show c=5 ∨ c=7 ∨ c=9 ∨ 11≤c by omega with rfl|rfl|rfl|h
  · exact fiveEven a (by omega) e x
  · exact sevenEven a (by omega) e x
  · exact nineEven a (by omega) e x
  exact CheckCoast.blocked h (by omega) e o x

theorem law (lt : c<a) (o : c%2=1) (s : a%2=1 ∨ 4*c≤a+3 ∨ (11≤c ∧ 4*c≤a+4)) (x : Nat) :
    opening a c x ↔ forecast a c x := by
  by_cases h : a%2=1
  · rw [Twins.entire (by omega) lt h o,forecast]; omega
  exact iff_of_false (blocked lt o (by omega) (by omega) x) (by unfold forecast; omega)

theorem second (lt : c<a) (o : c%2=1) (e : a%2=0) (s : 4*c≤a+3 ∨ (11≤c ∧ 4*c≤a+4)) :
    Wins a c .B (S a c) := by
  have g : Region a c := by unfold Region; omega
  rw [represent g .empty,show Physical.positive (S a c)=Physical.Board a c by
    funext y;exact propext (and_congr_right fun _=>Physical.monoid lt)]
  exact recursion.mpr ⟨id,fun ⟨x,p⟩ => blocked lt o e s x ((physicalOpen g).mpr p)⟩

theorem raw : ∀ a c : Nat, c<a → c%2=1 →
    (a%2=1 ∨ 4*c≤a+3 ∨ (11≤c ∧ 4*c≤a+4)) →
    (Wins a c .A (S a c) ↔ a%2=1) ∧ (Wins a c .B (S a c) ↔ a%2=0) ∧
    (∀ x, (0<x ∧ (∃ L:List Nat, L.sum=x ∧ ∀ g∈L, a≤g ∧ g≤2*a-c) ∧
       Physical.Lost a c (fun y => (0<y ∧ Physical.Sum a c y) ∧
         (y<x ∨ ¬∃ T:List Nat, T.sum=y-x ∧ ∀ h∈T, a≤h ∧ h≤2*a-c))) ↔
       a%2=1 ∧ a≤x ∧ x+c≤2*a ∧ x%2=1) := by
  intro a c lt o s
  have w := resultOfList (by omega) lt (law lt o s)
  unfold winner at w
  have f : Wins a c .A (S a c) ↔ a%2=1 := w.trans (by omega)
  refine ⟨f,⟨fun g => ?_,fun e => second lt o e (by omega)⟩,?_⟩
  · have := mt f.mpr (exclusive g); omega
  intro x
  rw [←and_assoc]
  apply Iff.trans (Physical.equiv lt).symm
  rw [law lt o s x,forecast]
  omega

#print axioms blocked
#print axioms law
#print axioms second
#print axioms raw
end CheckOddOffsets

