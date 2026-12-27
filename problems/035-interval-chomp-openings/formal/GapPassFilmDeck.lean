import CoastPassXOrd
import GapPassFilmMismatch
import GapPassFilmFour
import CoastPassHeightPlay
import CrestPassDawnLane
import ZeroPassClose2
namespace Screen.DuoPass.Film
open Interval Layers Current.Wide.Arch Current.Wide.Arch.Profile Current.Wide.Arch.CrestRead Current.Wide.Arch.CrestPass
open Screen.Coast Screen.Coast.Narrow Screen.DuoPass.FifthHigh
noncomputable section
variable {a c k n m i j r x y z t b u v : Nat} {P Q W R : Board}
set_option maxHeartbeats 3000000
set_option maxRecDepth 5000

structure Deck (a c k n j:Nat) (P:Board) : Prop where
  f:Room a c (3*a) P
  idx:2≤j ∧ j≤n ∧ (j=2 ∨ 4≤j)
  q0:P (3*a)
  q1:P (3*a+1)
  q23:4≤j → P (3*a+2) ∧ P (3*a+3)
  four:j=4 → ∀ z,4*a<z → z<4*a+4 → P z
  gap:¬P (3*a+j)
  upper:∀ z,n<z → z≤a → P (3*a+z)
  d:hs a P%2=1
  head:P (4*a+1)
  cap:∀ z,P z → z<4*a+j ∨ (4*a+k+j<z ∧ 4*a+k+4<z ∧ z≤5*a) ∨ (5*a+2≤z ∧ z<5*a+n)
  xp:pop P (4*a+1) (4*a+n+1)%2=1
  yp:pop P (4*a+k+1) (5*a+1)%2=1

variable (s:Bounds a c k n) (p:Deck a c k n j P)
include s p
theorem Deck.cross (l:4*a<x) (u:x<4*a+j) (h:P x) :
    Answer a c P x (3*a+(n+(x-4*a))) := by
  have :=s.sum;have :=s.offset;have :=s.l;have :=s.w;have :=s.e
  have :=p.idx
  let t:=n+(x-4*a)
  have ht:n<t ∧ t<k:=by unfold t;omega
  let T:=duo a c P x (3*a+t)
  have py:=p.upper t ht.1 (by omega)
  have eq (z) (u:z≤a): T (3*a+z) ↔ P (3*a+z) ∧ z≠t:=by
    unfold T duo cut D;rw [and_assoc];exact and_congr_right fun _=>by omega
  refine ⟨h,⟨py,by unfold D;omega⟩,xMatch (P:=T) s
    (CrestPass.kept s.toSize p.f (by omega) (by omega))
    ((eq 0 (by omega)).mpr ⟨p.q0,by omega⟩) ((eq 1 (by omega)).mpr ⟨p.q1,by omega⟩) ?_ ?_ ?_ ?_ ?_⟩
  · rw [show 4*a=3*a+a by omega,Nat.add_assoc (3*a) k n,eq _ (by omega),eq _ (by omega)]
    exact iff_of_true ⟨p.upper _ (by omega) (by omega),by omega⟩ ⟨p.upper _ (by omega) (by omega),by omega⟩
  · intro z v;have :=p.cap _ v.1.1;unfold T duo cut D t at v;omega
  · have d:=popDrop (P:=P) (Q:=T) (by omega:4*a+1≤x) (by omega:x<4*a+n+1) h (by
      intro z l u;unfold T duo cut D;rw [and_assoc];exact and_congr_right fun _=>by omega)
    have :=p.xp;omega
  · rw [popEq (Q:=CrestPass.hole a (cut a c P (3*a+t))) (by
      intro z l u;unfold CrestPass.hole;rw [eq _ (by omega),cut]
      exact not_congr (and_congr_right fun _=>by unfold D;omega))]
    rw [←Narrow.toggle (by omega) (by omega) py c]
    have :=p.d;unfold hs at this;omega
  apply maxTwo (i:=t) (j:=t)
  intro z l u g;unfold CrestPass.hole at g;rw [eq _ (by omega),and_iff_right (p.upper _ l (by omega))] at g;omega

theorem Deck.exit (l:n<t) (u:t≤a) (o:ys a k (cut a c P (3*a+t))%2=0)
    (v:t≠a ∨ ¬P (4*a+(k+n))) : Answer a c P (3*a+t) (4*a+1):=by
  have :=s.sum;have :=s.offset;have :=s.l;have :=s.w;have :=s.e
  have :=p.idx
  let T:=duo a c P (3*a+t) (4*a+1)
  have q:=p.upper t l u
  have eq (z) (u:z≤a): T (3*a+z) ↔ P (3*a+z) ∧ z≠t:=by
    unfold T duo cut D;rw [and_assoc];exact and_congr_right fun _=>by omega
  have cap (z) (g:T z) : segment a k n z:=by
    have :=p.cap _ g.1.1;unfold T duo cut D at g;unfold segment;omega
  have e:pop T (4*a+2) (4*a+n+1)%2=0:=by
    have w:=p.xp
    rw [Rim.popAdd _ (j:=4*a+2) (by omega) (by omega),
      popSingle (x:=4*a+1) (by omega) (by omega) p.head (by intros;omega)] at w
    rw [popEq (Q:=P) (by
      intro z l' u';unfold T duo cut;rw [and_iff_left (by unfold D;omega),and_iff_left (by unfold D;omega)])]
    omega
  have d:Narrow.even a T:=Narrow.oddPlus (by omega) (by omega) q (by omega) p.d c
  have f:Room a c (3*a) T:=CrestPass.kept s.toSize p.f (by omega) (by omega)
  have q0:=(eq 0 (by omega)).mpr ⟨p.q0,by omega⟩
  have q1:=(eq 1 (by omega)).mpr ⟨p.q1,by omega⟩
  refine ⟨q,⟨p.head,by unfold D;omega⟩,?_⟩
  change Loss a c off T
  by_cases r:t≤k
  · refine xEven s f q0 q1 ?_ e d (maxTwo (i:=t) (j:=t) ?_)
    · intro z g;have :=cap z g;unfold T duo cut D at g;unfold segment at this;omega
    intro z l u g;unfold CrestPass.hole at g;rw [eq _ (by omega),and_iff_right (p.upper _ l (by omega))] at g;omega
  refine merge s f q0 q1 cap e ?_ d (fun z l u=>(eq _ (by omega)).mpr ⟨p.upper _ l (by omega),by omega⟩)
    ⟨j,by omega,by omega,fun g=>p.gap g.1.1⟩ ?_
  · rw [popEq (Q:=cut a c P (3*a+t)) (by intro z l u;exact and_iff_left (by unfold D;omega))]
    exact o
  by_cases g:t≤k+n-1
  · left;rw [show 4*a=3*a+a by omega,Nat.add_assoc (3*a) k n,eq _ (by omega),eq _ (by omega)]
    exact iff_of_true ⟨p.upper _ (by omega) (by omega),by omega⟩ ⟨p.upper _ (by omega) (by omega),by omega⟩
  right;intro h
  have : t≠a:=v.resolve_right (fun g=>g h.1.1)
  exact h.1.2 (by unfold D;omega)

#print axioms Deck.cross
#print axioms Deck.exit
end
end Screen.DuoPass.Film
