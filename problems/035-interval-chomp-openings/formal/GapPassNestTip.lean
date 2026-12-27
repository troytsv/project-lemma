import GapPassNestLow
namespace Screen.DuoPass.Film
open Interval Layers Current.Wide.Arch Current.Wide.Arch.Profile Current.Wide.Arch.CrestRead Current.Wide.Arch.CrestPass
open Screen.Coast Screen.Coast.Narrow Screen.DuoPass.FifthHigh
noncomputable section
variable {a c k n m i j r x y z t b u : Nat} {P Q W R : Board}
set_option maxHeartbeats 3000000
set_option maxRecDepth 5000
namespace Nest
variable (s:Bounds a c k m) (v:Wave a c k m i P)
include s v

theorem Wave.stripTip (l:2≤j) (u:j≤i) (r:pop P (4*a+k+j+1) (5*a)%2=j%2):
    Answer a c P (3*a+j) (4*a+1):=by
  have :=s.sum;have :=s.offset;have :=s.l;have :=s.w;have :=s.e
  have :=v.il;have :=v.iu;have :=v.ie
  let T:=duo a c P (3*a+j) (4*a+1)
  have f:Room a c (3*a) P:=⟨v.f.toReady,fun z l r=>v.f.haveAt _ l (by omega)⟩
  have q (z) (w:z<a) (h:z≠j):T (3*a+z):=⟨⟨v.f.haveAt _ (by omega) (by omega),by unfold D;omega⟩,by unfold D;omega⟩
  have miss:∃ t,2≤t ∧ t≤m ∧ ¬T (3*a+t):=⟨j,l,by omega,fun g=>g.1.2 (.inl rfl)⟩
  have h:=v.f.haveAt (3*a+j) (by omega) (by omega)
  have d:hs a T%2=0:=Narrow.oddPlus (by omega) (by omega) h (by omega) (v.debt s) c
  have stops (z) (g:T z):Narrow.segment a k m z:=by
    have :=v.cap _ g.1.1;unfold T duo cut D at g;unfold Narrow.segment;omega
  have small (z) (l:4*a+2≤z) (u:z<4*a+m+1) : T z ↔ 4*a+2≤z ∧ z<4*a+j:=by
    refine ⟨fun g=>by have :=g.1.2;unfold D at this;omega,fun g=>?_⟩
    exact ⟨⟨v.head _ (by omega) (by omega),by unfold D;omega⟩,by unfold D;omega⟩
  have left:pop T (4*a+2) (4*a+m+1)%2=j%2:=by
    rw [Tandem.stripCount T (by omega:4*a+2≤4*a+2) (by omega:4*a+2≤4*a+j) (by omega) small];omega
  have right:pop T (4*a+k+1) (5*a)%2=j%2:=by
    rw [popEq (Q:=cut a c P (3*a+j)) (by intro z l r;exact and_iff_left (by unfold D;omega))]
    change ys a k (cut a c P (3*a+j))%2=j%2
    rw [leftTail s P (by omega) (by omega),r]
  have low:Room a c (3*a) T:=kept s.toSize f (by omega) (by omega)
  have q0:=q 0 (by omega) (by omega);have q1:=q 1 (by omega) (by omega)
  refine ⟨h,⟨v.head _ (by omega) (by omega),by unfold D;omega⟩,?_⟩
  by_cases even:j%2=0
  · exact bothFree (P:=T) s (pureY s) low q0 q1 stops (by omega) (by omega) d
      (fun t l r=>q t (by omega) (by omega)) miss
  exact bothOddBound (P:=T) s low q0 q1 stops miss
    ⟨2,by omega,by omega,by omega,(small _ (by omega) (by omega)).mpr (by omega),by intros;omega⟩
    (by omega) (by omega) d (.inr (fun t l r=>q _ (by omega) (by omega)))

#print axioms Wave.stripTip
end Nest
end
end Screen.DuoPass.Film
