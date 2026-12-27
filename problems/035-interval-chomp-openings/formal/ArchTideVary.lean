import ArchTideRuns
namespace Current.Wide.Arch
open Interval Watch
noncomputable section
variable {a c k n i j r h g m u t x y b : Nat} {P Q : Pos}
namespace Tide
open Profile CapeRead Relay Cape Bank
set_option maxHeartbeats 1800000
def free (x : Bool) : Joint := ⟨true,true,x,true⟩
def One (t u : Nat) := (u%2=0 ∧ (t=274 ∨ t=276)) ∨ (u%2=1 ∧ t=277)
theorem push (p : One t u) (x y : Bool) : One (stride (free x) (free y) t) (y.toNat+(x.toNat+u)) := by
  rcases p with ⟨e,rfl|rfl⟩ | ⟨e,rfl⟩ <;>cases x <;>cases y <;>
    simp only [One,Bool.toNat_true,Bool.toNat_false] <;>
    first | (left;exact ⟨by omega,by decide +kernel⟩) | (right;exact ⟨by omega,by decide +kernel⟩)
theorem close (p : One t u) (x y : Bool) (q : (y.toNat+(x.toNat+u))%2=0) :
    doneAt (free x) (free y) Profile.pair right t=1 := by
  rcases p with ⟨e,rfl|rfl⟩ | ⟨e,rfl⟩ <;>cases x <;>cases y <;>simp at q <;>
    first | omega | decide +kernel

variable {f : Nat → Joint}
theorem track (m : Nat) (v : 3+2*m< n) (e : f 1=Profile.pair)
    (p : ∀ i, 2≤i → i≤3+2*m → f i=free (ink P (k+i)))
    (q : pop P (k+2) (k+n)%2=0) (r : One t (pop P (k+(3+2*m+1)) (k+n))) :
    inside f right m t=1 := by
  induction m generalizing t with
  | zero =>
    have r₁:k+(3+2*0+1)=k+4:=by omega
    rw [r₁] at r
    rw [inside,p 3 (by omega) (by omega),p 2 (by omega) (by omega),e]
    apply close r
    rw [popFront P (by omega : k+2<k+n),popFront P (by omega : k+2+1<k+n)] at q
    rw [inkNat,inkNat];exact q
  | succ m ih =>
    rw [inside,p _ (by omega) (by omega),p _ (by omega) (by omega)]
    apply ih (by omega) (fun i l h=>p i l (by omega))
    rw [popFront P (by omega : k+(3+2*m+1)<k+n),
        popFront P (by omega : k+(3+2*m+1)+1<k+n),
        ←inkNat,←inkNat,Nat.add_assoc k (3+2*m+1) 1,
        Nat.add_assoc k (3+2*m+1+1) 1,show 3+2*m+1+1+1=3+2*(m+1)+1 by omega]
    exact push r _ _

theorem twoFree (m : Nat) (h : 3+2*m+4=n) (x : f n=gap) (y : f (n-1)=first)
    (e : f 1=Profile.pair) (p : ∀ i, 2≤i → i≤n-2 → f i=free (ink P (k+i)))
    (q : pop P (k+2) (k+n)%2=0) (z : ¬P (k+(n-1))) :
    inside f right m (header m f 12)=1 := by
  apply track m (by omega) e (fun i l h=>p i l (by omega)) q
  rw [header,h,x,show 3+2*m+3=n-1 by omega,y,p (3+2*m+2) (by omega) (by omega),
    p (3+2*m+1) (by omega) (by omega),popFront P (by omega : k+(3+2*m+1)<k+n),
    Nat.add_assoc k (3+2*m+1) 1,popFront P (by omega : k+(3+2*m+2)<k+n),
    ←inkNat,←inkNat,show k+(3+2*m+2)+1=k+(n-1) by omega,
    pop0 (by intro t d b u;apply z;rw [show k+(n-1)=t by omega];exact u)]
  cases ink P (k+(3+2*m+1)) <;>cases ink P (k+(3+2*m+2)) <;>
    simp only [One,Bool.toNat_true,Bool.toNat_false] <;>decide +kernel
#print axioms twoFree
end Tide
end
end Current.Wide.Arch

