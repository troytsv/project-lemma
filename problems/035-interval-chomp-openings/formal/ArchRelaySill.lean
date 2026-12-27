import ArchRelayChain
namespace Current.Wide.Arch
open Interval Watch
noncomputable section
variable {a c k n i j r h g m u t x y b : Nat} {P Q : Pos}
namespace Relay
open Profile CapeRead
set_option maxHeartbeats 750000
structure Sill (a c k n : Nat) (P : Pos) : Prop extends Ready a c P where
  bound : ∀ x, P x → x≤3*a+k
  zero : P (2*a)
  one : P (2*a+1)
  cap : ¬P (2*a+k+n)
  block : ∀ i, 2≤i → i<n → P (2*a+k+i)
  start : P (3*a)
  below : pop P (2*a) (3*a)%2=0
  above : pop P (3*a) (4*a)%2=1

def completeS (t : Token) :=
  hop Cape.A44 false (hop Cape.A43 true (hop Cape.A42 true (hop Cape.A41 (!t.d)
    (hop Cape.A40 false (hop Cape.A39 true (hop Cape.A38 t.q t.s))))))

theorem closeS (t : Token) (h : t∈v8 false) : completeS t=1 := by
  have e : (v8 false).all (fun z=>completeS z==1)=true := by decide +kernel
  exact beq_iff_eq.mp (List.all_eq_true.mp e _ h)

theorem beyondS (s : Size a c k n) (h : Sill a c k n P) :
    pop P (3*a+2) (4*a) = pop P (3*a+2) (3*a+k+1) := by
  have :=s.sum;have :=s.wide;have :=s.big;have :=s.offset
  rw [Rim.popAdd P (by omega : 3*a+2≤3*a+k+1) (by omega : 3*a+k+1≤4*a),
    pop0 (P:=P) (l:=3*a+k+1) (r:=4*a) (by intro z l _ p;have :=h.bound z p;omega),
    Nat.add_zero]
theorem sillD (s : Size a c k n) (o : n%2=1) (h : Sill a c k n P) (t : Nat) :
    ink P (2*a+k+1)= !(stamp a k P 2 t).d := by
  have :=s.sum;have :=s.wide;have :=s.big;have :=s.offset
  have v:=h.below
  have z:=popfull (P:=P) (l:=2*a+k+2) (r:=2*a+k+n) (by
    intro i l r
    rw [show i=2*a+k+(i-(2*a+k)) by omega]
    exact h.block _ (by omega) (by omega))
  rw [popFront P (by omega : 2*a<3*a), popFront P (by omega : 2*a+1<3*a),
    bit1 h.one,Rim.popAdd P (by omega : 2*a+2≤2*a+k+1) (by omega : 2*a+k+1≤3*a),
    popFront P (by omega : 2*a+k+1<3*a), show 2*a+k+1+1=2*a+k+2 by omega,
    Rim.popAdd P (by omega : 2*a+k+2≤2*a+k+n) (by omega : 2*a+k+n≤3*a),z,
    popFront P (by omega : 2*a+k+n<3*a),bit0 h.cap,bit1 h.zero,
    pop0 (l:=2*a+k+n+1) (r:=3*a) (by intro y l r;omega),← inkNat P (2*a+k+1)] at v
  change _ = !(odd (pop P (2*a+2) (2*a+k+1)))
  cases g : ink P (2*a+k+1) <;>simp [g] at v <;> simp [odd] <;>omega


theorem sillQ (s : Size a c k n) (h : Sill a c k n P) (t : Nat) :
    ink P (3*a+1)=(stamp a k P 2 t).q := by
  have :=s.sum;have :=s.wide;have :=s.big;have :=s.offset
  have v:=h.above
  rw [popFront P (by omega : 3*a<4*a),popFront P (by omega : 3*a+1<4*a),
      beyondS s h,bit1 h.start,←inkNat] at v
  change _ = odd (pop P (3*a+2) (3*a+k+1))
  cases g : ink P (3*a+1) <;> simp [g] at v <;> simp [odd] <;>omega

theorem sillRead (_s : Size a c k n) (h : Sill a c k n P) (l : 2≤i) (r : i<n) :
    joint a k P i=⟨(slot a P i).q,(slot a P i).d,false,true⟩ := by
  have z:=offB.mpr (show ¬P (3*a+k+i) by intro p;have :=h.bound _ p;omega)
  simp [joint,slot,z,onB.mpr (h.block i l r)]

theorem sillTop (s : Size a c k n) (h : Sill a c k n P) :
    joint a k P n=⟨(slot a P n).q,(slot a P n).d,false,false⟩ := by
  have :=s.big
  have z:=offB.mpr (show ¬P (3*a+k+n) by intro p;have :=h.bound _ p;omega)
  simp [joint,slot,z,offB.mpr h.cap]
end Relay
end
end Current.Wide.Arch

