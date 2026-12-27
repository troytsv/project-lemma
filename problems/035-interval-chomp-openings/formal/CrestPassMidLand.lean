import CrestPassRise
import EdgeFifthLastQ
import CoastPassXMatch
namespace Screen.DuoPass.Middle
open Interval Layers Current.Wide.Arch Current.Wide.Arch.CrestPass Screen.Coast
noncomputable section
variable {a c k m i j x y z u v : Nat} {P Q : Board}
set_option maxRecDepth 5000
set_option maxHeartbeats 1900000

structure Land (a c k m : Nat) (P : Board) : Prop where
  f : Room a c (4*a+1) P
  top : ∀ z, P z → 5*a+1<z → 6*a-2≤z

def left (a i : Nat) (P : Board) := pop P (4*a+1) (4*a+i)
def tail (a k i : Nat) (P : Board) := pop P (4*a+k+i+1) (5*a+1)

variable (s : Bounds a c k m) (h : Land a c k m P)
include s h

omit s in
theorem Land.room : Room a c (3*a) P := ⟨h.f.toReady,fun _ l u=>h.f.haveAt _ l (by omega)⟩

theorem Land.highH (e : pop P (4*a+k+2) (5*a-1)%2=0) :
    Answer a c P (4*a-1) (3*a+1) := by
  have :=s.sum;have :=s.offset;have :=s.l;have :=s.w;have :=s.e
  let W:Board:=fun z=>P z ∧ 4*a+k+2≤z ∧ z<5*a-1
  apply h.f.pairOn (by omega) (by omega) (by omega) (by omega) (by unfold D;omega)
  have eq:duo a c P (4*a-1) (3*a+1)=augment (EdgeFifth.foot a c) W:=by
    funext z;apply propext
    unfold augment EdgeFifth.foot W duo cut
    constructor
    · rintro ⟨⟨p,u⟩,d⟩;unfold D at u d
      by_cases g:z≤4*a
      · exact .inl ⟨h.f.ok.1 _ p,by omega⟩
      exact .inr ⟨p,by omega⟩
    rintro (⟨p,g,d,y⟩|⟨p,l,u⟩)
    · have q:P z:=by
        by_cases v:2*a≤z
        · exact h.f.haveAt _ v (by omega)
        have :=p.1;have w:=p.2
        rw [←Physical.monoid s.region.2.1,Interval.member s.region] at w
        exact h.f.gen _ (by omega) (by omega)
      exact ⟨⟨q,by unfold D;omega⟩,by unfold D;omega⟩
    exact ⟨⟨p,by unfold D;omega⟩,by unfold D;omega⟩
  rw [eq]
  apply EdgeFifth.fullLast s (fun _ b=>b.2)
  rw [popEq (Q:=P) (by intro z l r;exact and_iff_left ⟨l,r⟩)]
  exact e

theorem Land.cutRight (lx:3*a<x) (ux:x<4*a-1) (ly:3*a<y) (uy:y<4*a-1)
    (ne:x≠y) (li:1≤i) (ui:i≤m+1)
    (wall:∀ z, 4*a<z → (5*a+1<z → 6*a-2≤z) → (¬D a c x z ∧ ¬D a c y z ↔ z<4*a+i))
    (ev:left a i P%2=0) : Answer a c P x y := by
  have :=s.sum;have :=s.offset;have :=s.l;have :=s.w;have :=s.e
  let R:=duo a c P x y
  have g(z)(l:3*a≤z)(u:z≤4*a)(b:z≠x)(d:z≠y) : R z:=
    ⟨⟨h.f.haveAt _ (by omega) (by omega),by unfold D;omega⟩,by unfold D;omega⟩
  have high(z)(l:4*a<z):R z ↔ P z ∧ z<4*a+i:=by
    unfold R duo cut;rw [and_assoc];apply and_congr_right;intro p;exact wall _ l (h.top _ p)
  have d:Narrow.even a P:=by
    unfold Narrow.even;rw [pop0 (by intro z l u b;exact b (h.f.haveAt _ (by omega) (by omega)))]
  have e:Narrow.even a R:=Narrow.two lx (by omega) ly (by omega)
    (h.f.haveAt _ (by omega) (by omega)) (h.f.haveAt _ (by omega) (by omega)) ne d c
  have f:Room a c (3*a) R:=CrestPass.kept s.toSize h.room (by omega) (by omega)
  have sync : R (4*a) ↔ R (3*a+k+m) := by
    apply iff_of_true <;> exact g _ (by omega) (by omega) (by omega) (by omega)
  have few:pop (CrestPass.hole a R) (m+1) (k+1)≤2:=by
    apply maxTwo (i:=x-3*a) (j:=y-3*a)
    intro z l u p;apply Classical.byContradiction;intro h
    exact p (g _ (by omega) (by omega) (by omega) (by omega))
  have v:=g (3*a) (by omega) (by omega) (by omega) (by omega)
  apply h.f.pairOn (by omega) (by omega) (by omega) (by omega) (by unfold D;omega)
  by_cases g₀:i=1
  · exact Narrow.bare s f v (fun z q=>Nat.le_of_not_gt fun l=>by have :=(high z l).mp q;omega)
      (.inr sync) e few
  have neq : 3*a+1≠x ∧ 3*a+1≠y := by
    have :=wall (4*a+1) (by omega) (by omega);unfold D at this;omega
  refine Narrow.xMatch s f v (g _ (by omega) (by omega) neq.1 neq.2) sync ?_ ?_ e few
  · intro z q;by_cases l:4*a<z
    · have :=(high z l).mp q;omega
    omega
  rw [popRestrict (P:=P) (t:=4*a+i) (by omega) (by intro z l u;exact high _ (by omega))]
  exact ev

#print axioms Land.highH
#print axioms Land.cutRight

end
end Screen.DuoPass.Middle
