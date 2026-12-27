import GapPassComplete
namespace Screen.Coast.GapPass
open Interval Current.Wide.Arch Current.Wide.Arch.Profile Current.Wide.Arch.CrestRead
noncomputable section
variable {a c k n m r i j t x y z : Nat} {P R : Board}
set_option maxHeartbeats 1200000
set_option maxRecDepth 5000

open CrestPass

namespace Pivot
variable {v b : Nat}

def bead (b:Bool) : Joint := ⟨b,true,true,true⟩
abbrev openLane (s:Nat) (b:Bool) := s=197 ∧ b=false ∨ (s=216 ∨ s=199) ∧ b=true

theorem start (p:Bool) : openLane (openAt solid behindH (bead p) 7) p := by
  cases p <;> decide +kernel

theorem next (s:Nat) (p q:Bool) (d:openLane s p) :
    openLane (stride (bead p) (bead q) s) q := by
  rcases d with ⟨rfl,rfl⟩|⟨rfl|rfl,rfl⟩ <;> cases q <;> decide +kernel

theorem cross (s:Nat) (p:Bool) (d:openLane s p) :
    stride (bead p) behindH s=197 ∧ doneAt (bead p) behindH behindH right s=1 := by
  rcases d with ⟨rfl,rfl⟩|⟨rfl|rfl,rfl⟩ <;> decide +kernel

theorem close (p:Bool) : stride (bead p) (bead p) 197=197 ∧
    doneAt (bead p) (bead p) behindH right 197=1 := by cases p <;> decide +kernel

def Stitch (a v n:Nat) (P:Board) : Prop :=
  (¬P (3*a+v)) ∧
  (∀ j, 2≤j → j<v → j%2=0 → (P (3*a+j) ↔ P (3*a+(j+1)))) ∧
  (∀ j, v<j → j<n-1 → j%2=1 → (P (3*a+j) ↔ P (3*a+(j+1))))

theorem loop (d:Stitch a v n P) (e:v%2=0) (l:2≤v)
    (sig:∀ j,1≤j → j≤n → joint a k P j=bead (ink P (3*a+j)))
    (q1:¬P (3*a+1)) (r s:Nat) (u:3+2*r<n-1)
    (h:if 3+2*r<v then s=197 else openLane s (ink P (3*a+(3+2*r)))) :
    inside (joint a k P) right r s=1 := by
  have j1:joint a k P 1=behindH:=by rw [sig _ (by omega) (by omega),offB.mpr q1];rfl
  have tip (w:2≤v) (b:v≤n) : joint a k P v=behindH:=by rw [sig _ (by omega) b,offB.mpr d.1];rfl
  have same (z) (p:2≤z) (q:z+1<n-1) (o:z%2=0 ∧ z<v ∨ z%2=1 ∧ v<z) :
      ink P (3*a+z)=ink P (3*a+(z+1)) := by
    unfold ink;rw [propext (by rcases o with h|h;exact d.2.1 z p h.2 h.1;exact d.2.2 z h.2 (by omega) h.1 :
      P (3*a+z) ↔ P (3*a+(z+1)))]
  induction r generalizing s with
  | zero =>
    rw [inside,j1,sig 3 (by omega) (by omega)]
    split at h
    · rw [h,sig 2 (by omega) (by omega),same 2 (by omega) (by omega) (by omega)]
      exact (close _).2
    have : v=2:=by omega
    subst v
    rw [tip (by omega) (by omega)];exact (cross _ _ h).2
  | succ r ih =>
    rw [inside]
    apply ih _ (by omega)
    split at h
    · rw [ite_eq_left (by omega),h,sig _ (by omega) (by omega),sig _ (by omega) (by omega),
          same (3+2*r+1) (by omega) (by omega) (by omega)]
      exact (close _).1
    rw [sig _ (by omega) (by omega)]
    split
    · rw [show 3+2*r+1=v by omega,tip l (by omega)]
      exact (cross _ _ h).1
    rw [sig _ (by omega) (by omega),same (3+2*r) (by omega) (by omega) (by omega)]
    exact next _ _ _ h

#print axioms loop
end Pivot
end
end Screen.Coast.GapPass
