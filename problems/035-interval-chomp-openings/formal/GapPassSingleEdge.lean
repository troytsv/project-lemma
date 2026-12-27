import GapPassRope
namespace Screen.Coast.GapPass
open Interval Current.Wide.Arch Current.Wide.Arch.Profile Current.Wide.Arch.CrestRead
noncomputable section
variable {a c k n m r i j t x y z : Nat} {P R : Board}
set_option maxHeartbeats 1200000
set_option maxRecDepth 5000

open CrestPass
variable {g b u v : Nat}

variable (s : Bounds a c k n) (p : Single a c k n g r b P)
include s p

theorem Single.tag : aligned a k n P ∨ (EndTag a k n P ∧ P (3*a+(n-3)) ∧ edge a P (n-3)) := by
  have :=s.sum;have :=s.offset;have :=s.l;have :=s.w;have :=s.e
  have :=p.bound;have :=p.ev
  by_cases t:r+2=n
  case neg =>
    left
    have h:=p.ropes (k+n) (k+n+1) (.inr (.inr (.inl (by omega))))
    rw [←Nat.add_assoc,show 3*a+(k+n+1)=4*a by omega] at h
    exact h.symm
  have h:=p.ropes (r-1) (k+r+3) (.inr (.inr (.inr ⟨rfl,rfl⟩)))
  rw [show 3*a+(k+r+3)=4*a by omega,show r-1=n-3 by omega] at h
  have gh : ¬P (3*a+k+n):=by rw [show 3*a+k+n=3*a+(k+r+2) by omega];exact p.hh
  by_cases last : P (4*a)
  case neg=>exact .inl (iff_of_false last gh)
  right
  refine ⟨⟨last,gh,?_,fun _ l u=>p.band _ (by omega) (by omega),by rw [show n-2=r by omega];exact p.qr⟩,
    h.mpr last,?_⟩
  · intro j l u;rw [Nat.add_assoc];exact p.band _ (by omega) (by omega)
  have z : ∀ i, g≤i → i≤n-3 → i%2=1 → P (3*a+i) → edge a P i := by
    intro i
    induction i using Nat.strongRecOn with
    | ind i ih =>
      intro l u o v
      by_cases t : P (3*a+(i-1))
      case neg =>
        exact ⟨i-1,by omega,by omega,by omega,t,fun j a b=>by rwa [show j=i by omega]⟩
      have ne : i-1≠g := by intro e;rw [e] at t;exact p.qg t
      have q:=p.ropes (i-2) (i-1) (.inr (.inl (by omega)))
      obtain ⟨j,l',u',e,d,w⟩:=ih (i-2) (by omega) (by omega) (by omega) (by omega) (q.mpr t)
      refine ⟨j,l',by omega,e,d,?_⟩
      intro x a b
      by_cases y : x≤i-2
      · exact w x a y
      have : x=i-1 ∨ x=i:=by omega
      rcases this with rfl|rfl <;> assumption
  exact z _ (by omega) (by omega) (by omega) (h.mpr last)

theorem Single.wing : Answer a c P (3*a+1) (4*a+(k+r+1)) := by
  have :=s.sum;have :=s.offset;have :=s.l;have :=s.w;have :=s.e
  have :=p.bound;have :=p.ev
  let T:=duo a c P (3*a+1) (4*a+(k+r+1))
  refine ⟨p.q1,⟨(p.top _ (by omega)).mpr (.inr rfl),by unfold D;omega⟩,?_⟩
  have ft:Room a c (3*a) T:=CrestPass.kept s.toSize p.f (by omega) (by omega)
  have top (z) (w:T z) : z≤4*a := by
    by_cases l:z≤4*a
    · exact l
    obtain ⟨i,rfl⟩:=Nat.exists_eq_add_of_le (by omega:4*a≤z)
    have :=(p.top i (by omega)).mp w.1.1;have d:=w.1.2;have h:=w.2
    unfold D at d h;omega
  have q0:T (3*a):=⟨⟨p.q0,by unfold D;omega⟩,by unfold D;omega⟩
  have eq (z) (l:3*a+1<z) (u:z≤4*a) : T z ↔ P z :=
    ⟨fun v=>v.1.1,fun v=>⟨⟨v,by unfold D;omega⟩,by unfold D;omega⟩⟩
  have d:Narrow.even a T:=by
    have u:=Narrow.toggle (a:=a) (by omega) (by omega) p.q1 c
    unfold Narrow.even
    rw [popEq (Q:=CrestPass.hole a (cut a c P (3*a+1))) (by
      intro z v b;unfold CrestPass.hole;exact not_congr (and_iff_left (by unfold D;omega)))]
    have :=p.holes;omega
  rcases Single.tag s p with w|⟨z,_,v⟩
  · refine Narrow.bareAny (P:=T) s ft q0 top (.inr ?_) d
      ⟨n+1,by omega,by omega,(eq _ (by omega) (by omega)).mpr (p.band _ (by omega) (by omega))⟩
    rw [eq _ (by omega) (by omega),eq _ (by omega) (by omega)];exact w
  refine sharp (P:=T) s ft q0 (fun v=>v.1.2 (.inl rfl)) top d
    (z.copy s (fun _ l u=>eq _ (by omega) u)) (.inr ⟨?_,?_⟩)
  · exact pop0 (fun _ l r h=>h ((eq _ (by omega) (by omega)).mpr (p.band _ (by omega) (by omega))))
  obtain ⟨i,l,u,o,m,e⟩:=v
  exact ⟨i,l,u,o,fun q=>m q.1.1,fun j b t=>(eq _ (by omega) (by omega)).mpr (e j b t)⟩
#print axioms Single.tag
#print axioms Single.wing
end
end Screen.Coast.GapPass
