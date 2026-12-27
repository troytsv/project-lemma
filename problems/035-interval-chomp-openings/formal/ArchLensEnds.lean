import ArchLensKey
namespace Current.Wide.Arch
open Interval Watch
noncomputable section
variable {a c k n i j r h g m u t x y b : Nat} {P Q : Pos}
namespace Lens
open Profile CapeRead Relay Cape Mast
set_option maxHeartbeats 1800000
open Classical in
def view (P : Pos) (l r : Nat) : Ends :=
  if pop P l r=0 then .empty
  else .part (odd (pop P l r)) (decide (Low P l r true)) (decide (High P l r false))

theorem hit {l r : Nat} :
    (view P l r).wins=true ↔ pop P l r%2=1 ∧ Low P l r true ∧ High P l r false := by
  unfold view;split
  · next u=>simp [u,Ends.wins]
  simp [Ends.wins,odd,and_assoc]

theorem quiet {l r : Nat} (d : l<r) (t : ¬P l) : view P l r=view P (l+1) r := by
  have u:Low P l r true ↔ Low P (l+1) r true := by
    constructor
    · intro h y b e p w
      apply h y (by omega) e p
      intro z i j
      by_cases v:z=l
      · rw [v];exact t
      exact w _ (by omega) j
    intro h y b e p w
    have g:y≠l:=fun i=>t (i ▸ p)
    exact h _ (by omega) e p fun z i j=>w z (by omega) j
  have v:High P l r false ↔ High P (l+1) r false := by
    constructor
    · intro h y b;exact h y (by omega)
    intro h y b e p w
    have g:y≠l:=fun i=>t (i ▸ p)
    exact h _ (by omega) e p w
  unfold view
  rw [popFront P d,bit0 t,Nat.zero_add]
  split <;>simp [u,v]

theorem bright {l r : Nat} (d : l<r) (t : P l) :
    view P l r=Ends.push (odd l) (view P (l+1) r) := by
  classical
  have u:Low P l r true ↔ l%2=1 := by
    constructor
    · intro h;exact h l (Nat.le_refl l) d t (by intros;omega)
    intro g y b e _ w
    have m:y=l := Nat.le_antisymm (Nat.le_of_not_gt fun z=>w l (Nat.le_refl _) z t) b
    rw [m];exact g
  have e:=popFront P d;rw [bit1 t] at e
  by_cases w:pop P (l+1) r=0
  · have b : ∀ y, l+1≤y → y<r → ¬P y := by
      intro y i j p
      have v:=popDrop (Q:=fun z=>P z ∧ z≠y) i j p (by intros;rfl)
      omega
    have h:High P l r false ↔ l%2=1 := by
      constructor
      · intro g
        have x:=g l (Nat.le_refl l) d t (fun y v j=>b y v j)
        simp at x;omega
      intro g y i j p _
      have m:y=l := Nat.le_antisymm (Nat.le_of_not_gt fun v=>b y v j p) i
      rw [m];simp;omega
    simp [view,e,w,Ends.push,u,h,odd]
  have h:High P l r false ↔ High P (l+1) r false := by
    constructor
    · intro g y i;exact g y (by omega)
    intro g y i j p v
    obtain ⟨z,b,d,q⟩:=popPoint w
    have : y≠l:=fun i=>v z (by omega) d q
    exact g y (by omega) j p v
  have q:odd (1+pop P (l+1) r)=(!odd (pop P (l+1) r)) := by
    apply Bool.eq_iff_iff.mpr;simp [odd];omega
  have z:1+pop P (l+1) r≠0:=by omega
  unfold view
  simp only [e,z,w,ite_false,u,h,q,Ends.push]
  rfl
#print axioms bright
#print axioms hit
end Lens
end
end Current.Wide.Arch

