import GapPassFilmDeck
namespace Screen.DuoPass.Film
open Interval Layers Current.Wide.Arch Current.Wide.Arch.Profile Current.Wide.Arch.CrestRead Current.Wide.Arch.CrestPass
open Screen.Coast Screen.Coast.Narrow Screen.DuoPass.FifthHigh
noncomputable section
variable {a c k n m i j r x y z t b u v : Nat} {P Q W R : Board}
set_option maxHeartbeats 3000000
set_option maxRecDepth 5000

theorem smallOdd (s:Bounds a c k n) (f:Room a c (3*a) P) (h:P (3*a)) (one:P (3*a+1))
    (miss:¬P (3*a+2)) (same:P (4*a) ↔ P (3*a+k+n)) (head:P (4*a+1))
    (cap:∀ z,P z → 4*a<z → z=4*a+1 ∨ (4*a+k+4<z ∧ z<5*a-1))
    (d:hs a P%2=1) (e:ys a k P%2=1) : Loss a c off P:=by
  have :=s.sum;have :=s.offset;have :=s.l;have :=s.w;have :=s.e
  refine GapPass.tower s (fun {_}=>paired s) (b:=2)
    ⟨f,by omega,h,one,by omega,miss,same,?_,?_,d,e⟩
  · intro z l u;rwa [show z=4*a+1 by omega]
  intro z l p;have :=cap _ p l;omega

variable (s:Bounds a c k n) (p:Deck a c k n j P)
include s p

theorem Deck.ends (o:ys a k (cut a c P (3*a+(k+n)))%2=1) :
    Answer a c P (3*a+(k+n)) (4*a):=by
  have :=s.sum;have :=s.offset;have :=s.l;have :=s.w;have :=s.e
  have :=p.idx
  let T:=duo a c P (3*a+(k+n)) (4*a)
  have h:=p.upper (k+n) (by omega) (by omega)
  have q:cut a c P (3*a+(k+n)) (4*a):=⟨by
    rw [show 4*a=3*a+a by omega];exact p.upper _ (by omega) (by omega),by unfold D;omega⟩
  have low (z) (v:z<3*a+(k+n)): T z ↔ P z:=by
    unfold T duo cut;rw [and_iff_left (by unfold D;omega),and_iff_left (by unfold D;omega)]
  have keep (z) (v:4*a<z) (r:z≤4*a+n): T z ↔ P z:=by
    unfold T duo cut;rw [and_iff_left (by unfold D;omega),and_iff_left (by unfold D;omega)]
  have cap (z) (l:4*a<z) (r:T z) : z<4*a+j ∨ (4*a+k+j<z ∧ z<5*a-1 ∧ 4*a+k+4<z):=by
    have :=p.cap _ r.1.1;unfold T duo cut D at r;omega
  have d:hs a T%2=1:=by
    unfold hs T duo
    rw [←Narrow.toggle (by omega) (by omega) q c,←Narrow.toggle (by omega) (by omega) h c]
    have :=p.d;unfold hs at this;omega
  have e:ys a k T%2=1:=by
    unfold ys
    rw [popEq (Q:=cut a c P (3*a+(k+n))) (by intro z l u;exact and_iff_left (by unfold D;omega))]
    exact o
  have sync:T (4*a) ↔ T (3*a+k+n):=by
    rw [Nat.add_assoc];exact iff_of_false (fun g=>g.2 (.inl rfl)) (fun g=>g.1.2 (.inl rfl))
  have q23 (l:4≤j):T (3*a+2) ∧ T (3*a+3):=by
    rw [low _ (by omega),low _ (by omega)];exact p.q23 l
  have ju:j+2≤n:=by
    have g:=e;unfold ys at g
    obtain ⟨x,l,u,h⟩:=popPoint (show pop T (4*a+k+1) (5*a)≠0 by omega)
    have :=cap _ (by omega) h;omega
  have f:Room a c (3*a) T:=kept s.toSize p.f (by omega) (by omega)
  have q0:=(low _ (by omega:3*a<3*a+(k+n))).mpr p.q0
  have q1:=(low _ (by omega:3*a+1<3*a+(k+n))).mpr p.q1
  have miss:¬T (3*a+j):=fun t=>p.gap t.1.1
  refine ⟨h,q,?_⟩
  change Loss a c off T
  by_cases g:j≤4
  · refine GapPass.tower s (fun {_}=>paired s) (b:=j)
      ⟨f,by omega,q0,q1,q23,miss,sync,?_,cap,d,e⟩
    intro z l u
    rw [keep _ l (by omega)]
    by_cases r:j=4
    · exact p.four r _ l (by omega)
    rw [show z=4*a+1 by omega];exact p.head
  refine GapPass.height s (fun {_}=>paired s) (b:=j)
    ⟨f,by omega,q0,q1,q23,miss,sync,(keep _ (by omega) (by omega)).mpr p.head,?_,cap,d,e⟩
  rw [popEq (Q:=P) (by intro z l u;exact keep _ l (by omega))]
  exact p.xp

#print axioms Deck.ends
end
end Screen.DuoPass.Film
