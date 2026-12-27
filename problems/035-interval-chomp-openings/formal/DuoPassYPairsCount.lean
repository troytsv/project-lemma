import DuoPassYPairsDefs
import Separate
namespace Screen.DuoPass.Y
open Interval Current.Wide.Arch Current.Wide.Arch.CrestPass
open Current.Wide.Arch.Profile Current.Wide.Arch.CrestRead
noncomputable section
variable {a c k m i j x y t s b : Nat} {P Q : Board}
set_option maxRecDepth 5000
set_option maxHeartbeats 1200000


open Screen.Coast

theorem pairedCount (P : Board) (y d : Nat) (f : ∀ j, j<d → (P (y+2*j) ↔ P (y+2*j+1))) :
    pop P y (y+2*d)%2=0 := by
  induction d with
  | zero => rw [pop0 (by intro z l u;omega)]
  | succ d ih =>
    have b : bit P (y+2*d)=bit P (y+2*d+1) := by
      unfold bit; rw [propext (f d (by omega))]
    have g := ih (fun j l => f j (by omega))
    rw [show y+2*(d+1)=y+2*d+1+1 by omega,pop,pop,
      ite_eq_left (show y≤y+2*d+1 by omega),ite_eq_left (show y≤y+2*d by omega),b]
    omega

theorem Pairs.parity (s : Bounds a c k m) (t : Pairs a k m P) :
    pop P (3*a+3) (4*a+1)%2=0 := by
  have := s.sum; have := s.offset; have := s.e; have := s.w; have := s.l; have := s.odd
  have g := pairedCount P (3*a+3) ((m-2)/2) (by
    intro j l; rw [Nat.add_assoc]; exact t.lo _ (by omega) (by omega) (by omega))
  have u := pairedCount P (3*a+k+4) ((m-2)/2) (by
    intro j l; rw [Nat.add_assoc (3*a+k)]; exact t.hi _ (by omega) (by omega) (by omega))
  have v : pop P (3*a+m+1) (3*a+k+4) = 3*a+k+4-(3*a+m+1) := by
    apply popfull
    intro z l b; obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (show 3*a≤z by omega)
    exact t.mid _ (by omega) (by omega)
  rw [show 3*a+3+2*((m-2)/2)=3*a+m+1 by omega] at g
  rw [show 3*a+k+4+2*((m-2)/2)=4*a+1 by omega] at u
  rw [Gap.add P (j:=3*a+m+1) (by omega) (by omega),
    Gap.add P (l:=3*a+m+1) (j:=3*a+k+4) (by omega) (by omega),v]
  omega

theorem Punched.parity (s : Bounds a c k m) (t : Punched a k m P) :
    pop P (3*a+3) (4*a+1)%2=1 := by
  obtain ⟨W,f,j,l,u,d,q⟩ := t
  have a' := f.parity s
  have b := popDrop (Q:=P) (l:=3*a+3) (r:=4*a+1) (by omega) (by omega) d (by
    intro z p r; obtain ⟨j,rfl⟩:=Nat.exists_eq_add_of_le (show 3*a≤z by omega)
    rw [q _ (by omega) (by omega)]; apply and_congr_right;intro;omega)
  omega
#print axioms Punched.parity

end
end Screen.DuoPass.Y

