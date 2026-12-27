import ArchLensRow
namespace Current.Wide.Arch
open Interval Watch
noncomputable section
variable {a c k n i j r h g m u t x y b : Nat} {P Q : Pos}
namespace Lens
open Profile CapeRead Relay Cape Mast
set_option maxHeartbeats 1800000
variable {v : Bool} {X Y : Codes} {f : Act4} {b₁ b₂ : Bool}
theorem Tray.tick (s : Size a c k n) (o : n%2=1) (h : Tray a c k n j P)
    (p : Push f b₁ b₂ X Y) (l : 1≤i) (r : i≤n)
    (u : (t,tag a k j P v (i+1))∈X)
    (q : i%2=b₁.toNat) (w : i=n ↔ b₂=true) :
    (f t (joint a k (board a c P v) i),tag a k j P v i)∈Y := by
  apply p u
  have p₁:odd i=b₁:=by cases b₁ <;>simp [odd] at q ⊢ <;>omega
  have p₂:decide (i=n)=b₂:=by apply Bool.eq_iff_iff.mpr;simp [w]
  rw [←p₁,←p₂]
  exact h.advance s o l r

theorem Tray.endAt (s : Size a c k n) (o : n%2=1) (h : Tray a c k n j P)
    (p : (t,tag a k j P v 4)∈set4) :
    doneAt (joint a k (board a c P v) 3) (joint a k (board a c P v) 2)
      (joint a k (board a c P v) 1) (Profile.tip a (board a c P v)) t=1 ↔
      v=false ∧ (info a k P (j+1)).wins=true := by
  have :=s.big
  have r:=h.tick s o test7 (i:=3) (by omega) (by omega) p (by decide) (by simp <;>omega)
  have z:=h.tick s o test8 (i:=2) (by omega) (by omega) r (by decide) (by simp <;>omega)
  rw [h.tip s v,h.cell s (i:=1) (by omega) (by omega) v,ite_eq_left (show 1<j from h.lo)]
  have b:2≤j:=h.lo
  cases v
  · simp only [tag,ite_eq_left b,Bool.false_eq_true,ite_false] at z
    exact (downTest z).trans (by simp)
  simp only [tag,ite_eq_left b,ite_true] at z
  exact iff_of_false (lateTest z) (by simp)

theorem Tray.mid (s : Size a c k n) (o : n%2=1) (h : Tray a c k n j P)
    (w : 3+2*m<n) (p : (t,tag a k j P v (3+2*m+1))∈set4) :
    inside (joint a k (board a c P v)) (Profile.tip a (board a c P v)) m t=1 ↔
      v=false ∧ (info a k P (j+1)).wins=true := by
  induction m generalizing t with
  | zero => exact h.endAt s o p
  | succ m ih =>
    rw [show 3+2*(m+1)+1=3+2*m+2+1 by omega] at p
    have u:=h.tick s o test5 (by omega) (by omega) p (by simp <;>omega) (by simp <;>omega)
    have z:=h.tick s o test6 (i:=3+2*m+1) (by omega) (by omega) u (by simp <;>omega) (by simp <;>omega)
    rw [inside]
    exact ih (by omega) z

theorem Tray.test (s : Size a c k n) (o : n%2=1) (h : Tray a c k n j P)
    (b : n+(0+2*r)=k) (u : 3+2*m+4=n) (v : Bool) :
    inside (joint a k (board a c P v)) (Profile.tip a (board a c P v)) m
      (header m (joint a k (board a c P v)) (outside n (slot a (board a c P v)) r 3))=1 ↔
      v=false ∧ (info a k P (j+1)).wins=true := by
  have :=s.sum;have :=s.offset;have :=h.hi
  have e:info a k P (n+1)=.empty:=by
    unfold info view
    rw [pop0 (by intros;omega),ite_eq_left rfl]
  have p:(3,tag a k j P v (3+2*m+4+1))∈set0 := by
    rw [u];cases v <;>simp [tag,show ¬n+1≤j by omega,set0,e]
  have z:=h.tick s o test1 (by omega) (by omega) p (by simp <;>omega) (by simp <;>omega)
  have y:=h.tick s o test2 (i:=3+2*m+3) (by omega) (by omega) z (by simp <;>omega) (by simp <;>omega)
  have d:=h.tick s o test3 (i:=3+2*m+2) (by omega) (by omega) y (by simp <;>omega) (by simp <;>omega)
  have l:=h.tick s o test4 (i:=3+2*m+1) (by omega) (by omega) d (by simp <;>omega) (by simp <;>omega)
  rw [Quay.blankEnd r (fun i v w=>h.tail s v (by omega))]
  exact h.mid s o (by omega) l
#print axioms Tray.test
end Lens
end
end Current.Wide.Arch

