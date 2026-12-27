import GapPassFilmShortEnd
namespace Screen.DuoPass.Film
open Interval Layers Current.Wide.Arch Current.Wide.Arch.Profile Current.Wide.Arch.CrestRead Current.Wide.Arch.CrestPass
open Screen.Coast Screen.Coast.Narrow Screen.DuoPass.FifthHigh
noncomputable section
variable {a c k n m i j r x y z t b u v : Nat} {P Q W R : Board}
set_option maxHeartbeats 3000000
set_option maxRecDepth 5000

variable (s:Bounds a c k n) (p:Deck a c k n 2 P)
  (cap:∀ z,P z → z<5*a)
include s p cap

omit cap in
theorem Deck.thin (l:3*a+3≤x) (u:x≤3*a+n) (h:P x) (e:ys a k (cut a c P x)%2=1)
    (yn:cut a c P x (5*a-1)) (early:pop (cut a c P x) (4*a+k+1) (5*a-1)≠0):
    ¬goodAt a c off P x:=by
  have :=s.sum;have :=s.offset;have :=s.l;have :=s.w;have :=s.e
  have ev:pop (cut a c P x) (4*a+k+1) (5*a-1)%2=0:=by
    have t:=grow (cut a c P x) (show 4*a+k+1≤5*a-1 by omega)
    rw [bit1 yn,show 5*a-1+1=5*a by omega] at t
    unfold ys at e;omega
  obtain ⟨z,zl,zu,pz,mz⟩:=popMin early
  obtain ⟨w,wl,wu,pw,d⟩:=popOther zl zu pz ev
  have wz:z<w:=by apply Classical.byContradiction;intro no;exact mz w wl (by omega) pw
  have :=p.cap z pz.1
  let y:=z-a+1
  have v:3*a+k<y ∧ y<3*a+k+n:=by unfold y;omega
  have py:cut a c P x y:=⟨by rw [show y=3*a+(y-3*a) by omega];exact p.upper _ (by omega) (by omega),
    by unfold D;omega⟩
  refine Answer.reject (y:=y) ⟨h,py,
    smallOdd s (kept s.toSize p.f (by omega) (by omega))
      ⟨⟨p.q0,by unfold D;omega⟩,by unfold D;omega⟩
      ⟨⟨p.q1,by unfold D;omega⟩,by unfold D;omega⟩ (fun t=>p.gap t.1.1)
      ?_ ⟨⟨p.head,by unfold D;omega⟩,by unfold D;omega⟩ ?_
      (twice (by omega) (by omega) h (by omega) (by omega) py p.d) ?_⟩
  · rw [Nat.add_assoc]
    exact iff_of_true ⟨⟨by rw [show 4*a=3*a+a by omega];exact p.upper _ (by omega) (by omega),
      by unfold D;omega⟩,by unfold D;omega⟩
      ⟨⟨p.upper _ (by omega) (by omega),by unfold D;omega⟩,by unfold D;omega⟩
  · intro r pr l;have :=p.cap _ pr.1.1;have :=pr.2;unfold y D at this;omega
  unfold ys
  rw [popSingle (x:=z) (by omega) (by omega) ⟨pz,by unfold y D;omega⟩]
  intro t l r g
  by_cases zt:t<z
  · exact (mz t l zt g.1).elim
  have :=g.2;unfold y D at this;omega

theorem Deck.redo (l:3*a+3≤x) (u:x≤3*a+n) (h:P x) (yn:cut a c P x (5*a-1))
    (early:pop (cut a c P x) (4*a+k+1) (5*a-1)=0)
    (yl:3*a+3≤y) (yu:y<3*a+n) (d:y≠x) (py:P y):
    Deck a c k n 2 (duo a c P x y):=by
  have :=s.sum;have :=s.offset;have :=s.l;have :=s.w;have :=s.e
  have hy:cut a c P x y:=⟨py,by unfold D;omega⟩
  refine ⟨kept s.toSize p.f (by omega) (by omega),p.idx,
    ⟨⟨p.q0,by unfold D;omega⟩,by unfold D;omega⟩,⟨⟨p.q1,by unfold D;omega⟩,by unfold D;omega⟩,
    by omega,by omega,fun t=>p.gap t.1.1,
    fun z l r=>⟨⟨p.upper _ l r,by unfold D;omega⟩,by unfold D;omega⟩,
    twice (by omega) (by omega) h (by omega) (by omega) hy p.d,
    ⟨⟨p.head,by unfold D;omega⟩,by unfold D;omega⟩,fun z h=>p.cap _ h.1.1,?_,?_⟩
  · rw [popSingle (x:=4*a+1) (by omega) (by omega) ⟨⟨p.head,by unfold D;omega⟩,by unfold D;omega⟩]
    intro z l r g;have :=p.cap _ g.1.1;omega
  rw [popSingle (x:=5*a-1) (by omega) (by omega) ⟨yn,by unfold D;omega⟩]
  intro z l r g
  by_cases b:z<5*a-1
  · have :=popDrop (Q:=cut a c (cut a c P x) z) (r:=5*a-1) l b g.1
      (by intro i l u;exact and_congr_right fun _=>by unfold D;omega)
    omega
  have :=cap _ g.1.1
  omega
#print axioms Deck.redo
#print axioms Deck.thin
end
end Screen.DuoPass.Film
