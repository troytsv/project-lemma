import ForkDrySlot
import ForkDryEven
namespace Screen.DuoPass.Middle
open Interval Layers Current.Wide.Arch Current.Wide.Arch.CrestPass Screen.Coast
open FifthHigh
noncomputable section
variable {a c k m i j x y z u v : Nat} {P Q : Board}
set_option maxRecDepth 5000
set_option maxHeartbeats 1900000


theorem Mesh.pair (s : Bounds a c k m) (sy : Sync a c k m) (h : Mesh a c k m P)
    (d : hs a P%2=1) (l : 4*a+k<x) (v : P x) : Answer a c P (3*a+1) x := by
  have :=s.sum;have :=s.offset;have :=s.l;have :=s.w;have :=s.e
  have u : x<5*a := (h.cap _ v (by omega)).2
  have : 4*a+k+2<x:=Nat.lt_of_not_ge (fun g=>h.q2 (h.link s v (by omega) (by omega)))
  let R:=duo a c P (3*a+1) x
  refine ⟨h.q1,⟨v,by unfold D;omega⟩,sy (P:=R) ⟨kept s.toSize h.f (by omega) (by omega),
    ⟨⟨h.q0,by unfold D;omega⟩,by unfold D;omega⟩,
    fun j l u=>⟨⟨h.mid s _ l u,by unfold D;omega⟩,by unfold D;omega⟩,?_,?_,?_⟩
    (fun p=>p.1.2 (.inl rfl)) (fun p=>h.q2 p.1.1) (iff_of_true
      ⟨⟨h.a0,by unfold D;omega⟩,by unfold D;omega⟩
      ⟨⟨h.hm,by unfold D;omega⟩,by unfold D;omega⟩)⟩
  · intro z t e;have n:=t.1.2;unfold D at n
    exact h.cap _ t.1.1 (by omega)
  · change hs a (duo a c P (3*a+1) x)%2=0
    unfold duo;rw [FifthHigh.extra (by omega),Dawn.dual s h.q1 (by omega) (by omega)];omega
  have t:=popDrop (Q:=R) (by omega : 4*a+k+1≤x) u v (by
    intro i l r;unfold R;rw [duo_eq];apply and_congr_right;intro p
    have : 4*a+k+2<i :=Nat.lt_of_not_ge (fun g=>h.q2 (h.link s p (by omega) (by omega)))
    unfold Gone D;omega)
  have :=h.odd;unfold ys at this;omega

theorem Mesh.last (s : Bounds a c k m) (h : Mesh a c k m P)
    (d : hs a P%2=1) (r : ys a k (cut a c P (3*a+(k+m)))%2=1) :
    Answer a c P (3*a+(k+m)) (4*a) := by
  have :=s.sum;have :=s.offset;have :=s.l;have :=s.w;have :=s.e
  let R:=duo a c P (3*a+(k+m)) (4*a)
  have z : hs a R%2=1 := by
    unfold R duo hs
    rw [←Narrow.toggle (by omega) (by omega) (show cut a c P (3*a+(k+m)) (4*a) from
      ⟨h.a0,by unfold D;omega⟩) c,←Narrow.toggle (by omega) (by omega) h.hm c]
    unfold hs at d;omega
  refine ⟨h.hm,⟨h.a0,by unfold D;omega⟩,Odd.loss (P:=R) s (evenTop s) (closeBoth s).1
    ⟨⟨kept s.toSize h.f (by omega) (by omega),
      ⟨⟨h.q0,by unfold D;omega⟩,by unfold D;omega⟩,⟨⟨h.q1,by unfold D;omega⟩,by unfold D;omega⟩,
      ⟨⟨h.x1,by unfold D;omega⟩,by unfold D;omega⟩,?_⟩,fun p=>h.q2 p.1.1,z,?_⟩
    (fun p=>p.1.2 (.inl rfl))⟩
  · intro x p l
    by_cases g:4*a+1<x
    · exact .inr (h.cap _ p.1.1 g)
    have :=p.2;unfold D at this;omega
  unfold ys
  rw [popEq (Q:=cut a c P (3*a+(k+m))) (by intro x j u;exact and_iff_left (by unfold D;omega))]
  exact r

theorem Mesh.loss (s : Bounds a c k m) (sy : Sync a c k m)
    (h : Mesh a c k m P) (d : hs a P%2=1) : Loss a c off P := by
  have :=s.sum;have :=s.offset;have :=s.l;have :=s.w;have :=s.e
  induction n : count P (5*a) using Nat.strongRecOn generalizing P with
  | ind v ih =>
    refine Interval.recursion.mpr ⟨id,?_⟩
    rintro ⟨x,p,b⟩
    by_cases l : x≤3*a
    · exact Narrow.allLow s h.f h.q0 h.q1 (h.mid s _ (by omega) (by omega)) _ l ⟨p,b⟩
    by_cases g : 4*a+1<x
    · exact ((h.pair s sy d (h.cap _ p g).1 p).flip (by unfold D;omega)).reject ⟨p,b⟩
    by_cases u : x=4*a+1
    · subst x
      have r : ys a k (cut a c P (3*a+(m+1)))%2=0 := by
        unfold ys;rw [pop0 (by intro z l u p;exact p.2 (by unfold D;omega))]
      exact ((h.even s d (by omega) (by omega) (h.mid s _ (by omega) (by omega)) r).flip
        (by unfold D;omega)).reject ⟨p,b⟩
    by_cases w : x=4*a
    · subst x;exact h.exit s d ⟨p,b⟩
    obtain ⟨i,rfl⟩:=Nat.exists_eq_add_of_le (by omega : 3*a≤x)
    by_cases a' : i=1
    · subst i
      have e:=h.odd;unfold ys at e
      obtain ⟨y,l,u,q⟩:=popPoint (P:=P) (l:=4*a+k+1) (r:=5*a) (by omega)
      exact (h.pair s sy d (by omega) q).reject ⟨p,b⟩
    by_cases e : ys a k (cut a c P (3*a+i))%2=0
    · exact (h.even s d (by omega) (by omega) p e).reject ⟨p,b⟩
    by_cases t : i=k+m
    · subst i;exact (h.last s d (by omega)).reject ⟨p,b⟩
    have z:=h.go s (i:=i) (by omega) (by omega) (by omega)
    have ev : hs a (cut a c P (3*a+i))%2=0:=by rw [Dawn.dual s p (by omega) (by omega)];omega
    rcases z.choose s ev with no|⟨j,jl,ju,q,r⟩
    · exact no b
    have dec:=size_down (Q:=duo a c P (3*a+i) (3*a+j)) (fun _ p=>p.1.1) p
      (fun p=>p.1.2 (.inl rfl)) (5*a) (by omega)
    exact (Interval.recursion.mp b).2 ⟨_,q,ih _ (n ▸ dec) (z.go s jl ju r)
      (by rw [Dawn.dual s q (by omega) (by omega)];omega) rfl⟩

theorem soloUsing (s : Bounds a c k m) (sy : Sync a c k m) (f : Room a c (3*a) P)
    (q0 : P (3*a)) (q1 : P (3*a+1)) (q2 : ¬P (3*a+2)) (x1 : P (4*a+1))
    (cap : ∀ z, P z → 4*a+1<z → 4*a+k<z ∧ z<5*a) (a0 : P (4*a)) (hm : P (3*a+(k+m)))
    (d : hs a P%2=1) (y : ys a k P%2=1) : Loss a c off P :=
  Mesh.loss s sy ⟨f,q0,q1,q2,x1,cap,a0,hm,y⟩ d

#print axioms soloUsing
end
end Screen.DuoPass.Middle
