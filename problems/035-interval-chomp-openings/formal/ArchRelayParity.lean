import ArchRelayState
namespace Current.Wide.Arch
open Interval Watch
noncomputable section
variable {a c k n i j r h g m u t x y b : Nat} {P Q : Pos}
namespace Relay
open Profile CapeRead
set_option maxHeartbeats 750000
theorem joinD (s : Size a c k n) (o : n%2=1) (h : Base a c k n P) (t : Nat) :
    ink P (2*a+k+1)=(stamp a k P 2 t).d := by
  have :=s.sum;have :=s.wide;have :=s.big;have :=s.offset
  have v:=h.below
  have z:=popfull (P:=P) (l:=2*a+k+2) (r:=2*a+k+n) (by
    intro i l r
    rw [show i=2*a+k+(i-(2*a+k)) by omega]
    exact h.block _ (by omega) (by omega))
  have b : bit P (2*a+k+n)=bit P (2*a) := by
    by_cases l : P (2*a)
    · rw [bit1 l,bit1 (h.ends.mpr l)]
    rw [bit0 l,bit0 (fun p=>l (h.ends.mp p))]
  rw [popFront P (by omega : 2*a<3*a), popFront P (by omega : 2*a+1<3*a),
    bit1 h.one,Rim.popAdd P (by omega : 2*a+2≤2*a+k+1) (by omega : 2*a+k+1≤3*a),
    popFront P (by omega : 2*a+k+1<3*a), show 2*a+k+1+1=2*a+k+2 by omega,
    Rim.popAdd P (by omega : 2*a+k+2≤2*a+k+n) (by omega : 2*a+k+n≤3*a),z,
    popFront P (by omega : 2*a+k+n<3*a), b,
    pop0 (l:=2*a+k+n+1) (r:=3*a) (by intro y l r;omega),← inkNat P (2*a+k+1)] at v
  change _ = odd (pop P (2*a+2) (2*a+k+1))
  cases g : ink P (2*a+k+1) <;>simp [g] at v <;> simp [odd] <;>omega

theorem joinQ (s : Size a c k n) (h : Base a c k n P) (t : Nat) :
    ok (stamp a k P 2 t) (ink P (3*a+1)) (ink P (3*a)) (ink P (2*a))=true := by
  have :=s.sum;have :=s.wide;have :=s.big;have :=s.offset
  have v:=h.above
  rw [popFront P (by omega : 3*a<4*a),popFront P (by omega : 3*a+1<4*a),
      beyond s h,←inkNat,←inkNat] at v
  simp only [ok,stamp,Bool.and_eq_true,beq_iff_eq,Bool.or_eq_true,Bool.not_eq_true']
  refine ⟨⟨?_,?_⟩,?_⟩
  · cases x : ink P (3*a+1) <;> cases y : ink P (3*a) <;> simp [x,y] at v <;>
      simp [odd] <;>omega
  · by_cases p : P (3*a)
    · exact .inr (onB.mpr (h.linked p))
    exact .inl (offB.mpr p)
  by_cases p : P (2*a)
  · exact .inl (onB.mpr p)
  have f (x : Nat) (l : 3*a≤x) (r : x≤3*a+k) (t : P x) :=
    p (h.toReady.down s (Nat.le_refl _) t (by unfold D;omega))
  have w:=pop0 (P:=P) (l:=3*a+2) (r:=3*a+k+1) (by intro x l r;exact f x (by omega) (by omega))
  exact .inr (by simp [w,offB.mpr (f (3*a+1) (by omega) (by omega))])

theorem jointRead (_s : Size a c k n) (h : Base a c k n P) (l : 2≤i) (r : i<n) :
    joint a k P i=⟨(slot a P i).q,(slot a P i).d,false,true⟩ := by
  have z:=offB.mpr (show ¬P (3*a+k+i) by intro p;have :=h.bound _ p;omega)
  simp [joint,slot,z,onB.mpr (h.block i l r)]

theorem jointTop (s : Size a c k n) (h : Base a c k n P) :
    joint a k P n=⟨(slot a P n).q,(slot a P n).d,false,ink P (2*a)⟩ := by
  have :=s.big
  have z:=offB.mpr (show ¬P (3*a+k+n) by intro p;have :=h.bound _ p;omega)
  have g : ink P (2*a+k+n)=ink P (2*a) := by simp [ink,h.ends]
  simp [joint,slot,z,g]
end Relay
end
end Current.Wide.Arch

