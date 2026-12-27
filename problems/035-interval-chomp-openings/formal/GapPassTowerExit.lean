import GapPassTower
namespace Screen.Coast.GapPass
open Interval Current.Wide.Arch Current.Wide.Arch.Profile Current.Wide.Arch.CrestRead
noncomputable section
variable {a c k n m r i j t x y z : Nat} {P R : Board}
set_option maxHeartbeats 1200000
set_option maxRecDepth 5000

open CrestPass

open DuoPass.FifthHigh
variable {b : Nat}
variable (s : Bounds a c k n) (p : Tower a c k n b P)
include s p

theorem Tower.drop (l:2≤j) (u:j<k+n) (q:P (3*a+j))
    (z : ys a k (cut a c P (3*a+j))%2=1) :
    ∃ y,cut a c P (3*a+j) y ∧ Tower a c k n 2 (duo a c P (3*a+j) y) := by
  have :=s.sum;have :=s.offset;have :=s.l;have :=s.w;have :=s.e
  have :=p.idx
  obtain ⟨y,t,v,w,d,e⟩:=Tower.keep s p l u q z
  let T:=duo a c P (3*a+j) (3*a+y)
  have x : ¬T (3*a+2):=by
    intro k
    rcases d with rfl|rfl|rfl
    · exact k.1.2 (.inl rfl)
    · exact k.2 (.inl rfl)
    exact p.miss k.1.1
  refine ⟨_,t,CrestPass.kept s.toSize p.f (by omega) (by omega),by omega,
    ⟨⟨p.q0,by unfold D;omega⟩,by unfold D;omega⟩,⟨⟨p.q1,by unfold D;omega⟩,by unfold D;omega⟩,
    by omega,x,?_,?_,?_,?_,e⟩
  · exact ⟨fun r=>⟨⟨p.sync.mp r.1.1,by unfold D;omega⟩,by unfold D;omega⟩,
      fun r=>⟨⟨p.sync.mpr r.1.1,by unfold D;omega⟩,by unfold D;omega⟩⟩
  · intro z l u
    exact ⟨⟨p.full _ l (by omega),by unfold D;omega⟩,by unfold D;omega⟩
  · intro z b w
    have :=p.cap _ b w.1.1;have g:=w.1.2;have d':=w.2;unfold D at g d';omega
  · have h:=Tower.holes s p l u q
    unfold hs duo
    rw [←Narrow.toggle (by omega) (by omega) t c];unfold hs at h;omega

theorem Tower.tip (l : 4*a<x) (u : x<4*a+b) :
    Answer a c P x (3*a+(n+1)) := by
  have :=s.sum;have :=s.offset;have :=s.l;have :=s.w;have :=s.e
  have :=p.idx
  let T:=duo a c P x (3*a+(n+1))
  have q:=Tower.mid s p (n+1) (by omega) (by omega)
  have eq (z) (l:z≤4*a) : T z ↔ P z ∧ z≠3*a+(n+1):=by
    unfold T duo cut D; rw [and_assoc];exact and_congr_right fun _=>by omega
  have t (z) (v:4*a<z) : T z ↔ z<4*a+b ∧ z≠x:=by
    constructor
    · intro z'
      have :=p.cap _ v z'.1.1;have :=z'.1.2;have h:=z'.2;unfold D at this h;omega
    exact fun q=>⟨⟨p.full _ v q.1,by unfold D;omega⟩,by unfold D;omega⟩
  refine ⟨p.full _ l u,⟨q,by unfold D;omega⟩,Narrow.xMatch (P:=T) s
    (CrestPass.kept s.toSize p.f (by omega) (by omega)) ((eq _ (by omega)).mpr ⟨p.q0,by omega⟩)
    ((eq _ (by omega)).mpr ⟨p.q1,by omega⟩) ?_ ?_ ?_ ?_ ?_⟩
  · rw [eq _ (by omega),eq _ (by omega),and_iff_left (by omega),and_iff_left (by omega)];exact p.sync
  · intro z h;by_cases v:4*a<z
    · have :=(t z v).mp h;omega
    omega
  · have z:=popDrop (P:=fun z=>z<4*a+b) (Q:=T) (show 4*a+1≤x by omega)
      (show x<4*a+n+1 by omega) u (fun z l _=>t _ l)
    rw [Narrow.Tandem.stripCount (fun z=>z<4*a+b) (b:=4*a+1) (t:=4*a+b) (by omega) (by omega) (by omega)
      (by intros;omega)] at z
    omega
  · rw [popEq (Q:=CrestPass.hole a (cut a c P (3*a+(n+1)))) (by
      intro z l v;unfold CrestPass.hole;rw [eq _ (by omega),cut]
      exact not_congr (and_congr_right fun _=>by unfold D;omega))]
    exact Tower.holes s p (by omega) (by omega) q
  apply maxTwo (i:=n+1) (j:=n+1)
  intro z l v h
  apply Classical.byContradiction;intro r
  exact h ((eq _ (by omega)).mpr ⟨Tower.mid s p _ l (by omega),by omega⟩)

#print axioms Tower.tip
#print axioms Tower.drop
end
end Screen.Coast.GapPass
