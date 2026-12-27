import GapPassFrontTip
namespace Screen.Coast.GapPass
open Interval Current.Wide.Arch Current.Wide.Arch.Profile Current.Wide.Arch.CrestRead
noncomputable section
variable {a c k n m r i j t x y z : Nat} {P R : Board}
set_option maxHeartbeats 3400000
set_option maxRecDepth 5000

open CrestPass

open Narrow
namespace Solo


theorem lastPoint {b : Nat} (h : ∃ z, b≤z ∧ z<t ∧ P z) :
    ∃ y, b≤y ∧ y<t ∧ P y ∧ ∀ z, y<z → z<t → ¬P z := by
  induction t with
  | zero => obtain ⟨z,_,_,_⟩:=h;omega
  | succ t ih =>
    obtain ⟨z,l,u,p⟩:=h
    by_cases d : P t
    · exact ⟨t,by omega,by omega,d,by intros;omega⟩
    have ne : z≠t:=fun eq=>d (eq ▸ p)
    obtain ⟨y,g,r,e,m⟩:=ih ⟨z,l,by omega,p⟩
    exact ⟨y,g,by omega,e,fun x l u p=>by
      by_cases w : x=t
      · exact d (w ▸ p)
      exact m x l (by omega) p⟩

structure Link (a c k n i j : Nat) (P : Board) : Prop where
  f : Room a c (3*a) P
  l : 3≤i
  o : i%2=1
  g : i<j
  u : j≤n
  low : P (4*a+i)
  gap : ¬P (3*a+j)
  cap : ∀ z, P z → z≤4*a ∨ 4*a+i≤z ∧ z<4*a+j ∨ 4*a+k+j<z ∧ z≤5*a

theorem Link.turn (s : Bounds a c k n) (h : Link a c k n i j P)
    (hs : pop (CrestPass.hole a P) 1 (a+1)%2=0)
    (left : pop P (4*a+2) (4*a+n+1)%2=1)
    (right : pop P (4*a+k+1) (5*a+1)%2=1)
    (sync : P (4*a) ↔ P (3*a+k+n)) :
    ∃ y, P y ∧ Loss a c off (cut a c P y) := by
  have :=s.sum;have :=s.offset;have :=s.l;have :=s.w;have :=s.e;have :=h.g;have :=h.u;have :=h.l
  obtain ⟨z,l,u,q,b⟩:=lastPoint (popPoint (show pop P (4*a+k+1) (5*a+1)≠0 by omega))
  obtain ⟨t,rfl⟩:=Nat.exists_eq_add_of_le (by omega : 4*a+k≤z)
  have :=h.cap _ q
  have t' : j<t := by omega
  have mx (z) (p:P z) : z≤4*a+k+t := by
    have :=h.cap _ p;exact Nat.le_of_not_gt (fun y=>b z y (by omega) p)
  have need (z) (p:P z) (v:4*a+k+j<z) (r:z<4*a+k+t) : P (3*a+(t-1)) :=
    Islands.down s h.f p (by omega) (by unfold D;omega)
  obtain ⟨m,e,r,w,d⟩ : ∃ m, loose k n i t m ∧ P (3*a+m) ∧
      (∀ z,P z → 4*a+k+j<z → z<4*a+k+t → m=t-1) ∧
      (j≤m ∨ ¬cut a c P (3*a+m) (3*a+i+1)) := by
    by_cases z : P (3*a+(t-1))
    · have ne : t-1≠j := fun eq=>h.gap (by rwa [←eq])
      exact ⟨_,by unfold loose;omega,z,by intros;rfl,.inl (by omega)⟩
    by_cases v : P (3*a+(i+1))
    · exact ⟨_,by unfold loose;omega,v,fun z' p l u=>False.elim (z (need _ p l u)),
        .inr (fun q=>q.2 (.inl (by omega)))⟩
    obtain ⟨m,e,r⟩:=spare s h.f h.l h.o (by omega) (by omega) h.low q hs (fun _=>sync)
    exact ⟨_,e,r,fun z' p l u=>False.elim (z (need _ p l u)),
      .inr (fun q=>v (by rw [←Nat.add_assoc];exact q.1))⟩
  unfold loose at e
  let R:=cut a c P (3*a+m)
  have f : Room a c (3*a) R :=
    ⟨h.f.toReady.keep s.toSize (by omega),fun _ l u=>⟨h.f.haveAt _ l u,by unfold D;omega⟩⟩
  have first : R (4*a+i):=⟨h.low,by unfold D;omega⟩
  refine ⟨_,r,Single.loss (P:=R) s (i:=i) (t:=t)
    ⟨f,h.l,h.o,by omega,by omega,first,⟨q,by unfold D;omega⟩,?_,?_,?_,?_⟩
    ⟨j,by omega,h.u,fun v=>h.gap v.1⟩⟩
  · intro z p
    have :=h.cap z p.1;have :=mx _ p.1
    have y:=p.2;unfold D at y
    by_cases w' : 4*a+k+j<z ∧ z<4*a+k+t
    · have :=w z p.1 w'.1 w'.2;omega
    omega
  · rcases d with d|d
    · rw [popEq (Q:=P) (by intro z l u;exact and_iff_left_of_imp (fun p=>by have :=h.cap _ p;unfold D;omega))]
      exact left
    rw [popSingle (by omega) (by omega) first]
    intro z l u p
    have :=h.cap _ p.1
    by_cases z' : z=4*a+i
    · exact z'
    exact False.elim (d (Islands.down s f p (by omega) (by unfold D;omega)))
  · unfold R;rw [←toggle (by omega) (by omega) r c];omega
  intro t'
  unfold R cut D;rw [sync];exact and_congr_right fun _=>by omega

#print axioms Link.turn
end Solo
end
end Screen.Coast.GapPass
