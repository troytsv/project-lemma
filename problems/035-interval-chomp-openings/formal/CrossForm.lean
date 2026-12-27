import CrossFlat
namespace Screen.Coast.Cross
open Interval Layers Current.Wide.Arch Current.Wide.Arch.Profile Current.Wide.Arch.CrestRead Current.Wide.Arch.CrestPass
open Screen.Coast Screen.Coast.Narrow
noncomputable section
variable {a c k n m i j r x y z t b u v : Nat} {P Q W : Board}
set_option maxHeartbeats 3800000
set_option maxRecDepth 5000

def kinds (n i j b:Nat) :=
  (3≤i ∧ i<n ∧ i%2=1 ∧ (j=i ∨ j=i+1) ∧ b=i) ∨
  (i=n-1 ∧ j=n-2 ∧ b=n-2) ∨
  (i=n ∧ n-1≤j ∧ j≤n+1 ∧ b=n)

def hard (n j b:Nat) := b%2=0 ∧ j≤n

structure Form (a c k n i j b:Nat) (P:Board) : Prop where
  f:Room a c (4*a+1) P
  bnd:kinds n i j b
  top:∀ z,4*a<z → z≤5*a → (P z ↔ z≠4*a+i ∧ z≠4*a+k+j)
  cap:∀ z,P z → z<5*a+b
  sign:pop P (5*a+1) (5*a+b)%2=1 ↔ hard n j b

variable (s:Bounds a c k n) (h:Form a c k n i j b P)
include s h

theorem Form.prefix (l:1≤t) (u:t≤n+2) :
    pop P (4*a+1) (4*a+t)+(if i<t then 1 else 0) = t-1 := by
  have :=s.sum;have :=s.offset;have :=s.l;have :=s.w;have :=s.e;have :=h.bnd;unfold kinds at this
  have e:=Wing.Front.countSlot (P:=P) (x:=4*a+i) (Nat.le_refl _)
     (by omega:4*a+1≤4*a+t) (Nat.le_refl _)
     (by intro z l u;rw [h.top _ (by omega) (by omega)];omega)
  split at e <;> split <;> omega

theorem Form.suffix (l:1≤t) (u:t≤n) :
    pop P (4*a+k+t+1) (5*a+1)+(if t<j then 1 else 0) = n+1-t := by
  have :=s.sum;have :=s.offset;have :=s.l;have :=s.w;have :=s.e;have :=h.bnd;unfold kinds at this
  have e:=Wing.Front.countSlot (P:=P) (x:=4*a+k+j) (Nat.le_refl _)
     (by omega:4*a+k+t+1≤5*a+1) (Nat.le_refl _)
     (by intro z l u;rw [h.top _ (by omega) (by omega)];omega)
  split at e <;> split <;> omega

theorem Form.select (l:1≤t) (u:t≤n) :
    ¬goodAt a c off P (3*a+t) ∨ (hard n j b ∧ t=b) := by
  have :=s.sum;have :=s.offset;have :=s.l;have :=s.w;have :=s.e;have :=h.bnd;unfold kinds at this
  by_cases g:pop P (4*a+1) (4*a+t)%2=0
  · exact .inl (early s h.f l u g).reject
  have d:=h.prefix s l (show t≤n+2 by omega)
  by_cases y:pop P (4*a+k+t+1) (5*a+1)%2=0
  · have r:2≤t:=by split at d <;> omega
    exact .inl (firstReply s h.f r u y).reject
  have v:=h.suffix s l u
  right;unfold hard
  split at d <;> split at v <;> omega

theorem Form.shoulder (l:4*a-n≤x) (u:x<4*a-1) :
    ¬goodAt a c off P x := by
  have :=s.sum;have :=s.offset;have :=s.l;have :=s.w;have :=s.e;have :=h.bnd;unfold kinds at this
  by_cases g:i<n
  · have e:=h.prefix s (by omega:1≤n) (by omega)
    rw [ite_eq_left g] at e
    exact (flat (x:=x) (y:=3*a+n) (i:=n) s h.f (by omega) (by omega)
      (by omega) (by omega) (by omega) (by omega) (by omega)
      (by intro z l;unfold D;omega) (by omega)).reject
  have e:=h.prefix s (by omega:1≤n+2) (by omega)
  rw [ite_eq_left (by omega)] at e
  exact (flat (x:=x) (y:=3*a+(n+2)) (i:=n+2) s h.f (by omega) (by omega)
    (by omega) (by omega) (by omega) (by omega) (by omega)
    (by intro z l;unfold D;omega) (by omega)).reject

#print axioms Form.select
#print axioms Form.shoulder
end
end Screen.Coast.Cross
