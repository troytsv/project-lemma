import ArchTideThird
namespace Current.Wide.Arch
open Interval Watch
noncomputable section
variable {a c k n i j r h g m u t x y b : Nat} {P Q : Pos}
namespace Tide
open Profile CapeRead Relay Cape Bank
set_option maxHeartbeats 1800000
theorem Deep.yes (h : Deep a c k n P)
    (t : 2*a≤i ∧ i+1<3*a ∨ 3*a≤i ∧ i≤3*a+k+1)
    (v : ¬D a c x i) (u : ¬D a c y i) : ink (duo a c P x y) i=true := by
  refine onB.mpr ⟨⟨?_,v⟩,u⟩
  rcases t with ⟨l,r⟩|⟨l,r⟩
  · exact h.row _ l r
  exact h.allQ _ l r

theorem Deep.no (h : Deep a c k n P)
    (u : i=3*a-1 ∨ (4*a≤i+1 ∧ i<4*a+k) ∨ D a c x i ∨ D a c y i) :
    ink (duo a c P x y) i=false := by
  refine offB.mpr fun p=>?_
  rcases u with rfl|⟨w,z⟩|q
  · exact h.hole p.1.1
  · have :=h.bound i p.1.1;omega
  exact q.elim p.1.2 p.2

theorem Deep.side (s : Size a c k n) (h : Deep a c k n P)
    (l : 1≤j) (r : j<n) (w : n+1<k) (d : k-1≤t) (e : t≤k) :
    let Q:=duo a c P (2*a+k+j) (2*a+t)
    (∀ i, 1≤i → i≤n → joint a k Q i=if i=j ∨ i=n then gap else first) ∧
    tip a Q=right ∧
    (∀ i, n<i → i≤k → slot a Q i=if i<t then both else if i=t then dark else lit) := by
  have :=s.sum;have :=s.offset;have :=s.big
  refine ⟨?_,?_,?_⟩
  · intro i v g
    split <;>simp only [joint,gap,first,Joint.mk.injEq]
    all_goals repeat' apply And.intro
    all_goals first | apply h.yes | apply h.no
    all_goals try unfold D
    all_goals omega
  · simp only [tip,right,Tip.mk.injEq]
    all_goals repeat' apply And.intro
    all_goals first | apply h.yes | apply h.no
    all_goals try unfold D
    all_goals omega
  intro i v g
  split
  · simp only [slot,both,Slot.mk.injEq]
    constructor <;> apply h.yes <;>try unfold D
    all_goals omega
  split <;>simp only [slot,dark,lit,Slot.mk.injEq]
  all_goals constructor
  all_goals first | apply h.yes | apply h.no
  all_goals try unfold D
  all_goals omega
#print axioms Deep.side
end Tide
end
end Current.Wide.Arch

