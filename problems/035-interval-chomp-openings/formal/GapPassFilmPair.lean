import GapPassFilmStop
namespace Screen.DuoPass.Film
open Interval Layers Current.Wide.Arch Current.Wide.Arch.Profile Current.Wide.Arch.CrestRead Current.Wide.Arch.CrestPass
open Screen.Coast Screen.Coast.Narrow Screen.DuoPass.FifthHigh
noncomputable section
variable {a c k n m i j r x y z t b u v : Nat} {P Q W R : Board}
set_option maxHeartbeats 3000000
set_option maxRecDepth 5000
theorem pairCount (s:Bounds a c k n) (l:4*a+k<b) (r:t≤5*a+n)
    (p:P x) (q:P y) (d:y≠x) (x1:b≤x) (x2:x<t) (y1:b≤y) (y2:y<t) :
    pop (duo a c P x y) b t + 2 = pop P b t := by
  have :=s.sum;have :=s.offset;have :=s.l;have :=s.w;have :=s.e
  have h:=popDrop (Q:=cut a c P x) x1 x2 p (by
    intro z l r;unfold cut D;exact and_congr_right fun _=>by omega)
  have g:=popDrop (Q:=duo a c P x y) y1 y2 (show cut a c P x y from ⟨q,by unfold D;omega⟩)
    (by intro z l r;exact and_congr_right fun _=>by unfold D;omega)
  omega

theorem pairLow (s:Bounds a c k n) (l:4*a+k<x) (r:4*a+k<y) (zle:z≤4*a+n):
    duo a c P x y z ↔ P z:=by
  have :=s.sum;have :=s.offset;have :=s.l;have :=s.w;have :=s.e
  unfold duo cut;rw [and_iff_left (by unfold D;omega),and_iff_left (by unfold D;omega)]

variable (s:Bounds a c k n) (p:Deck a c k n j P)
include s p
theorem Deck.remove (px:P x) (py:P y) (d:y≠x) (l:4*a+k<x) (r:4*a+k<y)
    (both:x≤5*a ∧ y≤5*a ∨ 5*a<x ∧ 5*a<y):
    Deck a c k n j (duo a c P x y):=by
  have :=s.sum;have :=s.offset;have :=s.l;have :=s.w;have :=s.e
  have :=p.idx
  have eq (z) (v:z≤4*a+n):duo a c P x y z ↔ P z:=pairLow s l r v
  refine ⟨kept s.toSize p.f (by omega) (by omega),p.idx,(eq _ (by omega)).mpr p.q0,
    (eq _ (by omega)).mpr p.q1,?_,?_,fun h=>p.gap h.1.1,
    fun z l r=>(eq _ (by omega)).mpr (p.upper z l r),?_,(eq _ (by omega)).mpr p.head,
    fun z h=>p.cap _ h.1.1,?_,?_⟩
  · intro j;rw [eq _ (by omega),eq _ (by omega)];exact p.q23 j
  · intro h z v w;exact (eq _ (by omega)).mpr (p.four h _ v w)
  · unfold hs;rw [popEq (Q:=CrestPass.hole a P) (by intro z l r;exact not_congr (eq _ (by omega)))];exact p.d
  · rw [popEq (Q:=P) (by intro z l r;exact eq _ (by omega))];exact p.xp
  rcases both with b|b
  · have :=pairCount (b:=4*a+k+1) (t:=5*a+1) s (by omega) (by omega) px py d
      (by omega) (by omega) (by omega) (by omega)
    have :=p.yp;omega
  rw [popEq (Q:=P) (by
    intro z l r;unfold duo cut;rw [and_iff_left (by unfold D;omega),and_iff_left (by unfold D;omega)])]
  exact p.yp

theorem Deck.tip (tip:P (5*a)) : ys a k P%2=0:=by
  have :=s.sum;have :=s.offset;have :=s.l;have :=s.w;have :=s.e
  have :=p.idx
  have :=p.yp;rw [grow _ (by omega),bit1 tip] at this;unfold ys;omega

theorem Deck.noTip (tip:¬P (5*a)) : ys a k P%2=1:=by
  have :=s.sum;have :=s.offset;have :=s.l;have :=s.w;have :=s.e
  have :=p.idx
  have :=p.yp;rw [grow _ (by omega),bit0 tip] at this;unfold ys;omega

theorem Deck.unseat (v:4*a+k<x) (u:x≤5*a) (px:P x):
    ys a k (duo a c P (3*a+1) x)%2=0 ∨ x<5*a ∧ P (5*a) :=by
  have :=s.sum;have :=s.offset;have :=s.l;have :=s.w;have :=s.e
  have :=p.idx
  by_cases g:x<5*a ∧ P (5*a)
  · exact .inr g
  left
  unfold ys
  have h:=popDrop (P:=P) (Q:=duo a c P (3*a+1) x) (l:=4*a+k+1) (r:=5*a+1)
    (by omega) (by omega) px (by
      intro z l r;refine ⟨fun q=>⟨q.1.1,fun e=>q.2 (.inl e.symm)⟩,fun q=>?_⟩
      have :=p.cap _ q.1;exact ⟨⟨q.1,by unfold D;omega⟩,by unfold D;omega⟩)
  rw [grow _ (by omega),bit0 (by
    intro t;apply g;exact ⟨by have :=t.2;unfold D at this;omega,t.1.1⟩)] at h
  have :=p.yp;omega

#print axioms Deck.remove
#print axioms Deck.unseat
end
end Screen.DuoPass.Film
