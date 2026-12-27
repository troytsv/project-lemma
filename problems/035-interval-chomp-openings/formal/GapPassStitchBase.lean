import GapPassStitch
namespace Screen.Coast.GapPass
open Interval Current.Wide.Arch Current.Wide.Arch.Profile Current.Wide.Arch.CrestRead
noncomputable section
variable {a c k n m r i j t x y z : Nat} {P R : Board}
set_option maxHeartbeats 1200000
set_option maxRecDepth 5000

open CrestPass

namespace Pivot
variable {v b : Nat}

theorem base (s:Bounds a c k n) (f:Room a c (3*a) P) (q0:P (3*a))
    (q1:¬P (3*a+1)) (d:Stitch a v n P) (e:v%2=0) (l:2≤v) (u:v≤n-2)
    (gap:¬P (3*a+(n-1))) (upper:∀ i,n≤i → i<a → P (3*a+i))
    (cap:∀ z,P z → z<4*a) : Loss a c off P := by
  have :=s.sum;have :=s.offset;have :=s.l;have :=s.w;have :=s.e
  have mid:pop (CrestPass.hole a P) (n+1) (k+1)=0:=
    pop0 (fun j l u p=>p (upper j (by omega) (by omega)))
  refine readBoard s.toSize s.e (by omega) f q0 (fun z p=>Nat.le_of_lt (cap z p)) (by omega) ?_
  intro m t b g _
  rw [mid] at g
  simp only [rim,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at g
  have _:t=7:=by omega
  subst t
  have sig (j) (v:1≤j) (w:j≤n): joint a k P j=bead (ink P (3*a+j)):=by
    unfold joint
    rw [onB.mpr (f.haveAt (2*a+j) (by omega) (by omega)),onB.mpr (f.haveAt (2*a+k+j) (by omega) (by omega)),
      Nat.add_assoc (3*a) k,onB.mpr (upper (k+j) (by omega) (by omega))]
    rfl
  have high:joint a k P (3+2*m+3)=solid:=by
    rw [b,sig n (by omega) (by omega),onB.mpr (upper n (by omega) (by omega))];rfl
  have pen:joint a k P (3+2*m+2)=behindH:=by
    rw [show 3+2*m+2=n-1 by omega,sig _ (by omega) (by omega),offB.mpr gap];rfl
  rw [offB.mpr (show ¬P (4*a) by intro h;have :=cap _ h;omega)]
  refine loop d e l sig q1 m _ (by omega) ?_
  rw [header,high,pen,sig _ (by omega) (by omega)]
  split
  · have : 3+2*m+1=v:=by omega
    rw [this,offB.mpr d.1];decide +kernel
  rw [show ink P (3*a+(3+2*m))=ink P (3*a+(3+2*m+1)) by
    unfold ink;rw [propext (d.2.2 (3+2*m) (by omega) (by omega) (by omega))]]
  exact start _

structure Edge (a c k n v b:Nat) (P:Board) : Prop where
  f:Room a c (3*a) P
  idx:2≤b ∧ b≤v ∧ v≤n-2 ∧ b%2=0 ∧ v%2=0
  st:Stitch a v n P
  first:∀ i,i<b → P (3*a+i)
  miss:¬P (3*a+b)
  gap:¬P (3*a+(n-1))
  upper:∀ i,n≤i → i<a → P (3*a+i)
  top:∀ z,4*a≤z → (P z ↔ (4*a<z ∧ z<4*a+b) ∨ z=4*a+k+n)
  odd:pop (CrestPass.hole a P) 1 (a+1)%2=1

variable (s:Bounds a c k n) (p:Edge a c k n v b P)
include s p

theorem Edge.last : Answer a c P (3*a+1) (4*a+k+n) := by
  have :=s.sum;have :=s.offset;have :=s.l;have :=s.w;have :=s.e
  have :=p.idx
  let T:=duo a c P (3*a+1) (4*a+k+n)
  have q (z) (j:2≤z) (g:z<a) : T (3*a+z) ↔ P (3*a+z):=by
    unfold T duo cut;rw [and_iff_left (by unfold D;omega),and_iff_left (by unfold D;omega)]
  refine ⟨p.first 1 (by omega),⟨(p.top _ (by omega)).mpr (by omega),by unfold D;omega⟩,
    base s (v:=v) (P:=T) (CrestPass.kept s.toSize p.f (by omega) (by omega))
      ⟨⟨p.first 0 (by omega),by unfold D;omega⟩,by unfold D;omega⟩ (fun h=>h.1.2 (.inl rfl))
      ⟨fun h=>p.st.1 h.1.1,?_,?_⟩ (by omega) (by omega) (by omega) (fun h=>p.gap h.1.1)
      (fun z l u=>(q _ (by omega) u).mpr (p.upper _ l u)) ?_⟩
  · intro z l r d;rw [q _ (by omega) (by omega),q _ (by omega) (by omega)];exact p.st.2.1 z l r d
  · intro z l r d;rw [q _ (by omega) (by omega),q _ (by omega) (by omega)];exact p.st.2.2 z l r d
  intro z h;apply Nat.lt_of_not_ge;intro g
  have :=(p.top z g).mp h.1.1;unfold T duo cut D at h;omega

#print axioms Edge.last
end Pivot
end
end Screen.Coast.GapPass
