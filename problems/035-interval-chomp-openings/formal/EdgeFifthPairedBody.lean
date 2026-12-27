import EdgeFifthPairedRead
import DuoPassYPairs
namespace Screen.DuoPass.EdgeFifth
open Interval Current.Wide.Arch Current.Wide.Arch.Profile Current.Wide.Arch.CrestRead Current.Wide.Arch.CoastPass
noncomputable section
open Current.Wide.Arch
variable {a c k n i j r m x y t : Nat} {P : Board}
set_option maxHeartbeats 1200000
set_option maxRecDepth 5000

variable {b : Nat}

theorem pairBody (s : Screen.Coast.Bounds a c k m) (p : Y.Pairs a k m P)
    (l : 4≤j) (u : j≤m) (g : ∀ z, j-1≤z → z≤m → P (3*a+z))
    (len : 3+2*b+3=m) {R : Board}
    (gd : ∀ z, z<a → (R (2*a+z) ↔ z≠k+j ∧ z≠k+y))
    (gq : ∀ z, z<a → (R (3*a+z) ↔ P (3*a+z) ∧ z<k+y))
    (q1 : ¬P (3*a+1)) (q2 : ¬P (3*a+2))
    (mode : j=m ∧ y=1 ∨ j<m ∧ y=2) :
    CrestRead.inside (joint a k R) right b (header b (joint a k R) 7)=1 := by
  have :=s.sum;have :=s.offset;have :=s.w;have :=s.l
  have high (z) (lo : 3≤z) (hi : z≤m) (ne : z≠j) :
      joint a k R z=⟨ink P (3*a+z),true,false,true⟩ := by
    simp only [joint,Joint.mk.injEq,onB,offB]
    rw [Nat.add_assoc (3*a) k,Nat.add_assoc (2*a) k]
    refine ⟨Bool.eq_iff_iff.mpr ?_,(gd _ (by omega)).mpr (by omega),?_,(gd _ (by omega)).mpr (by omega)⟩
    · rw [onB,onB,gq _ (by omega),and_iff_left (by omega : z<k+y)]
    exact fun v=>by have :=((gq _ (by omega)).mp v).2;omega
  have fill (z) (lo : j-1≤z) (hi : z≤m) (ne : z≠j) : joint a k R z=first := by
    rw [high z (by omega) hi ne,onB.mpr (g z lo hi)];rfl
  apply readPaired b l
  · have mid := p.mid (k+1) (by omega) (by omega)
    rcases mode with mode|mode
    · left; refine ⟨by omega,?_⟩
      simp only [joint,lastN,pair,Joint.mk.injEq,onB,offB]
      refine ⟨⟨?_,?_,?_,?_⟩,⟨?_,?_,?_,?_⟩⟩
      all_goals try rw [Nat.add_assoc]
      all_goals first | rw [gd _ (by omega)];omega | rw [gq _ (by omega)];rintro ⟨a,b⟩;first | contradiction | omega
    right; refine ⟨by omega,?_⟩
    simp only [joint,behindH,lastN,Joint.mk.injEq,onB,offB]
    refine ⟨⟨?_,?_,?_,?_⟩,⟨?_,?_,?_,?_⟩⟩
    all_goals try rw [Nat.add_assoc]
    all_goals first | rw [gd _ (by omega)];omega | rw [gq _ (by omega)];exact ⟨mid,by omega⟩
                    | rw [gq _ (by omega)];rintro ⟨a,b⟩;first | contradiction | omega
  · simp only [joint,notch,Joint.mk.injEq,onB,offB]
    rw [Nat.add_assoc (3*a) k,Nat.add_assoc (2*a) k,gq _ (by omega),gd _ (by omega),
      gq _ (by omega),gd _ (by omega)]
    exact ⟨⟨g _ (by omega) u,by omega⟩,by omega,fun v=>by have :=v.2;omega,by omega⟩
  · constructor
    · intro i x z;rw [high _ x (by omega) (by omega)]
      cases ink P (3*a+i) <;> decide
    intro i x z v
    rw [high _ x (by omega) (by omega),high _ (by omega) (by omega) (by omega)]
    have eq : ink P (3*a+i)=ink P (3*a+(i+1)) := by
      apply Bool.eq_iff_iff.mpr
      rw [onB,onB,←Nat.add_assoc]
      exact p.lo i x (by omega) v
    rw [eq]
  · exact fill _ (by omega) (by omega) (by omega)
  intro z a b;exact fill z (by omega) (by omega) (by omega)
#print axioms pairBody
end
end Screen.DuoPass.EdgeFifth
