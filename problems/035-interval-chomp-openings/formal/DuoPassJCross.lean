import DuoPassJTwo
namespace Screen.DuoPass.Y.Jump
open Interval Current.Wide.Arch Current.Wide.Arch.CrestPass
open Current.Wide.Arch.Profile Current.Wide.Arch.CrestRead
noncomputable section
variable {a c k m i j x y t s b : Nat} {P Q : Board}
set_option maxRecDepth 5000
set_option maxHeartbeats 1200000

open Screen.Coast Cycle
variable {r z u v : Nat} {W : Board}

theorem Position.crossHere (s : Bounds a c k m) (g : Position a c k m j t P)
    (p : Frame a k m j P) (w : P (4*a+k+(j+1)))
    (d : x=2 ∧ y=k+(j+1)+1 ∨ y=2 ∧ x=k+(j+1)+1) (px : P (3*a+x)) :
    Reply a c k m j x P := by
  have :=s.sum;have :=s.offset;have :=s.w;have :=s.l;have :=s.e;have :=s.odd
  have :=g.l;have :=g.u;have :=g.o;have :=g.e;have :=g.tl;have :=g.tu

  have b :=strip s g.f (i:=j+1) (by omega) (by omega) w
  have y' : P (3*a+(k+(j+1)+1)) := by
    rw [←Nat.add_assoc (3*a),←Nat.add_assoc (3*a)]
    exact (p.hi _ (by omega) (by omega) (by omega)).mp (by rw [Nat.add_assoc];exact b _ (by omega) (by omega))
  have py : cut a c P (3*a+x) (3*a+y) := by
    refine ⟨?_,by unfold D;omega⟩
    rcases d with u|u;rw [u.2];exact y';rw [u.1];exact g.q2
  let R:=duo a c P (3*a+x) (3*a+y)
  have q (z) (l : 3≤z) (u : z≤a) : R (3*a+z) ↔ P (3*a+z) ∧ z≠k+(j+1)+1 := by
    unfold R;rw [duo_eq];unfold Gone D;exact and_congr_right fun _=>by omega
  refine g.pass s (by omega) (by omega) (by omega) (by omega) px py (by omega) ?_ ?_
  · have t : R (4*a+k+(j+1)) := ⟨⟨w,by unfold D;omega⟩,by unfold D;omega⟩
    rw [popSingle (by omega) (by omega) t (by
      intro z l u v;have :=g.top _ v.1.1;have :=v.1.2;have :=v.2;unfold D at *;omega)]
  change Pairs a k m R ∨ ∃ i, Fork a k m i R
  right
  refine ⟨j+1,by omega,by omega,by omega,fun z l u=>(q _ (by omega) (by omega)).mpr ⟨b _ l u,by omega⟩,?_,?_,?_,?_⟩
  · rw [show j+1-1=j by omega];exact fun d=>g.miss d.1.1
  · rw [Nat.add_assoc (3*a),q _ (by omega) (by omega)];omega
  · intro z l u e v
    have b:=p.lo z l u e (by omega)
    rw [Nat.add_assoc] at b ⊢
    rw [q _ (by omega) (by omega),q _ (by omega) (by omega),b];exact and_congr_right fun _=>by omega
  intro z l u e v
  have b:=p.hi z l u e
  rw [Nat.add_assoc (3*a) k,Nat.add_assoc (3*a) (k+z)] at b ⊢
  rw [q _ (by omega) (by omega),q _ (by omega) (by omega),b];exact and_congr_right fun _=>by omega

def Extra (a m j : Nat) (P : Board) := ∃ z, j<z ∧ z+2≤m ∧ z%2=0 ∧ ¬P (3*a+z)

theorem Position.crossLater (s : Bounds a c k m) (g : Position a c k m j t P)
    (p : Frame a k m j P) (l : j+3≤i) (u : i≤m) (e : i%2=0) (v : P (4*a+k+i))
    (w : x=i-1 ∧ y=k+i+1 ∨ y=i-1 ∧ x=k+i+1)
    (extra : i=m → Extra a m j P) :
    Reply a c k m j x P := by
  have :=s.sum;have :=s.offset;have :=s.w;have :=s.l;have :=s.e;have :=s.odd
  have :=g.l;have :=g.u;have :=g.o;have :=g.e;have :=g.tl;have :=g.tu

  have b := strip s g.f (i:=i) (by omega) u v
  have ly : P (3*a+(i-1)) := (p.lo _ (by omega) (by omega) (by omega) (by omega)).mpr
    (by rw [show 3*a+(i-1)+1=3*a+i by omega];exact b _ (by omega) (by omega))
  have hy : P (3*a+(k+i+1)) := by
    rw [←Nat.add_assoc,←Nat.add_assoc]
    exact (p.hi _ (by omega) u e).mp (by rw [Nat.add_assoc];exact b _ (by omega) (by omega))
  have px : P (3*a+x) := by rcases w with w|w <;> first | rwa [w.1] | rwa [w.2]
  have py : cut a c P (3*a+x) (3*a+y) := by
    refine ⟨?_,by unfold D;omega⟩
    rcases w with w|w <;> first | rwa [w.1] | rwa [w.2]
  have z (j : Nat) := pairRemains (P:=P) (x:=x) (y:=y) (z:=j) s (by omega) (by omega)
    (by omega) (by omega)
  refine g.fresh s (by omega) (by omega) (by omega) (by omega) px py (.inr (by omega)) (by omega) (by omega) ?_ ?_
  · have t : duo a c P (3*a+x) (3*a+y) (4*a+k+i) :=
      ⟨⟨v,by unfold D;omega⟩,by unfold D;omega⟩
    rw [popSingle (by omega) (by omega) t (by
      intro z l u w;have :=w.1.2;have :=w.2;unfold D at *;omega)]
  right
  refine ⟨i,l,u,e,?_,?_,?_,?_,?_,?_⟩
  · intro j l u; exact (z _ (by omega) (by omega)).mpr ⟨b _ l u,by omega⟩
  · rw [z _ (by omega) (by omega)];omega
  · rw [Nat.add_assoc (3*a),z _ (by omega) (by omega)];omega
  · intro j l u o ne nj
    have q := p.lo j l u o nj
    rw [Nat.add_assoc] at q ⊢
    rw [z _ (by omega) (by omega),z _ (by omega) (by omega),q];apply and_congr_right;intro;omega
  · intro j l u o ne
    have q := p.hi j l u o
    rw [Nat.add_assoc (3*a) k, Nat.add_assoc (3*a) (k+j)] at q ⊢
    rw [z _ (by omega) (by omega),z _ (by omega) (by omega),q];apply and_congr_right;intro;omega
  intro w;obtain ⟨z,l,u,e,p⟩:=extra w
  exact ⟨z,l,u,e,fun v=>p v.1.1⟩
#print axioms Position.crossHere
#print axioms Position.crossLater

end
end Screen.DuoPass.Y.Jump

