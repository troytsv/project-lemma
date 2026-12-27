import Tiny123Upper
import Tiny123Star
namespace Interval.Tiny
noncomputable section
variable {a b x y u v r m : Nat} {P Q : Board}
set_option maxHeartbeats 1200000

/- At the a+1 attack the reply will be 2a−2. Removing that point allows 0
to clear the entire upper row together with any low attack from 2 to a−1. -/
def Bridge (a r : Nat) (P : Board) :=
  ∀ z, P z ↔ z<r ∨ (a≤z ∧ z≤2*a ∧ z≠a+1 ∧ z≠2*a-2)

theorem bridge (s : Size a r) (g : Bridge a r P) : Calm a P := by
  have :=s.low;have :=s.row
  have row z (u : z<a) : P z ↔ z<r := by rw [g];omega
  apply defend (fun _=>⟨0,by omega,(row _ (by omega)).mpr (by omega)⟩)
  intro x p
  rw [g] at p
  by_cases pair : x=1 ∨ x=2*a
  · obtain ⟨y,t⟩ : ∃ y, (x=1 ∧ y=2*a) ∨ (x=2*a ∧ y=1) := by
      rcases pair with e|e
      · exact ⟨2*a,by omega⟩
      exact ⟨1,by omega⟩
    refine ⟨y,⟨(g _).mpr (by omega),by unfold D;omega⟩,star s ?_⟩
    intro z;unfold duo cut D;rw [g];omega
  by_cases d : x<a
  · by_cases b : x=0
    · apply drop s row (by omega : x<r) (by omega : 2<r) (by omega)
      intro z q v; rw [g] at q; unfold Gone D;omega
    apply drop s row (by omega : x<r) (by omega : 0<r) (by omega)
    intro z q v; rw [g] at q; unfold Gone D;omega
  obtain ⟨y,t,e⟩ : ∃ y t, (x=a ∧ y=a+2 ∧ t=y) ∨ (x≠a ∧ y=a ∧ t=x) := by
    by_cases b : x=a
    · exact ⟨a+2,a+2,by omega⟩
    exact ⟨a,x,by omega⟩
  refine ⟨y,⟨(g _).mpr (by omega),by unfold D;omega⟩,upper s ?_ ?_ ?_⟩
  · intro z d;unfold duo cut D;rw [g];omega
  · intro z d w;unfold duo cut D at w;rw [g] at w;omega
  have m:=removeSeveral (a:=a) (x:=t) (P:=duo a 3 P x y)
    (by intro z u v;unfold duo cut D;rw [g];omega)
    (by unfold duo cut D;rw [g];omega) (by omega) (by omega) (by omega) s.low
  have :=s.parity
  omega

#print axioms bridge
end
end Interval.Tiny

