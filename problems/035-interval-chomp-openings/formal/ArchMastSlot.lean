import ArchMastData
namespace Current.Wide.Arch
open Interval Watch
noncomputable section
variable {a c k n i j r h g m u t x y b : Nat} {P Q : Pos}
namespace Mast
open Profile CapeRead Relay Cape Bank Beam
set_option maxHeartbeats 1900000
structure Plank (a c k n j : Nat) (P : Pos) : Prop extends Ready a c P where
  l : 2≤j
  r : j≤n
  cap : ∀ z, P z → z<4*a
  drow : ∀ z, 2*a≤z → z<3*a → (P z ↔ z≠2*a+j)
  linked : P (3*a) → P (3*a+1)
  low : pop P (3*a) (3*a+k+1)%2=0
  high : pop P (3*a+k+1) (4*a)%2=0

theorem Plank.erased (s : Size a c k n) (p : Plank a c k n j P)
    (g : 3*a+j≤x) (b : x≤3*a+k+j) : ¬P x := by
  have :=s.sum;have :=s.offset;have :=s.wide;have :=p.r
  intro w
  have l:=p.toReady.down s (by omega : 2*a≤2*a+j) w (by unfold D;omega)
  exact (p.drow _ (by omega) (by omega)).mp l rfl

theorem Plank.endSlots (s : Size a c k n) (p : Plank a c k n j P)
    (l : n<i) (r : i≤k) : slot a P i=lit := by
  have :=s.sum;have :=s.offset;have :=p.r
  exact slotLit.mpr ⟨p.erased s (by omega) (by omega),(p.drow _ (by omega) (by omega)).mpr (by omega)⟩

def record (a k j : Nat) (P : Pos) (i t : Nat) : Signal :=
  ⟨t,odd (pop P (3*a+i) (3*a+k+1)+pop P (3*a+k+i) (4*a)),decide (i≤j)⟩

theorem Plank.cutEven (s : Size a c k n) (p : Plank a c k n j P) :
    (record a k j P (j+1) t).bit=false := by
  have :=s.offset;have :=s.sum;have :=s.wide;have :=p.r
  have w:=p.high
  rw [Rim.popAdd _ (by omega : 3*a+k+1≤3*a+k+(j+1)) (by omega : 3*a+k+(j+1)≤4*a),
      pop0 (by intro z l r;exact p.erased s (by omega) (by omega)),Nat.zero_add] at w
  simp only [record,pop0 (P:=P) (l:=3*a+(j+1)) (r:=3*a+k+1)
    (by intro z l r;exact p.erased s (by omega) (by omega)),Nat.zero_add,odd,w]
  decide

theorem allowed (s : Size a c k n) (p : Plank a c k n j P)
    (g : 1≤i) (b : i≤n) :
    joint a k P i ∈ options4 (record a k j P (i+1) t) := by
  have :=s.sum;have :=s.offset;have :=s.wide;have :=p.r
  have z:=onB.mpr ((p.drow (2*a+k+i) (by omega) (by omega)).mpr (by omega))
  by_cases d : i=j
  · subst i
    have x:=offB.mpr (p.erased s (x:=3*a+j) (by omega) (by omega))
    have y:=offB.mpr (p.erased s (x:=3*a+k+j) (by omega) (by omega))
    have w:=offB.mpr (show ¬P (2*a+j) by rw [p.drow _ (by omega) (by omega)];simp)
    have q : (record a k j P (j+1) t).seen=false:=by simp [record]
    simp [joint,z,x,y,w,options4,q,p.cutEven s,cutD]
  have w:=onB.mpr ((p.drow (2*a+i) (by omega) (by omega)).mpr (by omega))
  by_cases f : i<j
  · have e : (record a k j P (i+1) t).seen=true:=by simp [record];omega
    have y:=offB.mpr (p.erased s (x:=3*a+k+i) (by omega) (by omega))
    cases u : ink P (3*a+i) <;>simp [options4,e,joint,y,u,w,z,stem]
  have e : (record a k j P (i+1) t).seen=false:=by simp [record];omega
  have x:=offB.mpr (p.erased s (x:=3*a+i) (by omega) (by omega))
  cases u : ink P (3*a+k+i) <;>simp [options4,e,joint,x,u,w,z,crown]

theorem step {f : Act4} {l r : Box} (v : Pass4 f l r) (s : Size a c k n)
    (p : Plank a c k n j P) (g : 1≤i) (b : i≤n)
    (w : Holds l (record a k j P (i+1) t)) :
    Holds r (record a k j P i (f t (joint a k P i))) := by
  have :=s.sum;have :=s.offset;have :=s.wide
  have d : decide (i≤j) = (decide (i+1≤j) || !ink P (2*a+i)) := by
    apply Bool.eq_iff_iff.mpr
    simp [ink,p.drow (2*a+i) (by omega) (by omega)]
    omega
  have e : record a k j P i (f t (joint a k P i))=
      feed4 f (record a k j P (i+1) t) (joint a k P i) := by
    unfold record feed4 joint
    simp only
    rw [d,popFront P (by omega : 3*a+i<3*a+k+1),popFront P (by omega : 3*a+k+i<4*a),
        ←inkNat,←inkNat,Bank.parity,Nat.add_assoc (3*a) i 1,Nat.add_assoc (3*a+k) i 1]
  rw [e]
  exact v _ w _ (allowed s p g b)
#print axioms step
end Mast
end
end Current.Wide.Arch

