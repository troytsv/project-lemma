import GapPassBox
namespace Screen.Coast.GapPass
open Interval Current.Wide.Arch Current.Wide.Arch.Profile Current.Wide.Arch.CrestRead
noncomputable section
variable {a c k n m r i j t x y z : Nat} {P R : Board}
set_option maxHeartbeats 1200000
set_option maxRecDepth 5000

open CrestPass

theorem boxLoss (s : Bounds a c k n) (b : Box a c k n P) : Loss a c off P := by
  have :=s.sum;have :=s.offset;have :=s.l;have :=s.w;have :=s.e
  induction r : count P (5*a) using Nat.strongRecOn generalizing P with
  | ind t ih =>
    have go {x y} (p : P x) (d : ¬D a c x y) (q : P y) (h : Box a c k n (duo a c P x y)) :
        Answer a c P x y := by
      have :=b.cap _ p
      have dec := size_down (Q:=duo a c P x y) (fun _ p=>p.1.1) p
        (fun p=>p.1.2 (.inl rfl)) (5*a) (by omega)
      exact ⟨p,⟨q,d⟩,ih _ (r ▸ dec) h rfl⟩
    obtain ⟨i,u,v,_,pi⟩:=b.stock 0
    refine Interval.recursion.mpr ⟨id,?_⟩
    rintro ⟨x,p,d⟩
    by_cases l : x≤3*a
    · exact Narrow.localLow s b.f b.q0 b.q1 ⟨i,u,v,pi⟩
        (fun _ p=>by have :=b.cap _ p;omega) b.d x l ⟨p,d⟩
    by_cases q : 4*a<x
    · have :=b.cap _ p
      obtain ⟨y,l',u',py,ne⟩:=popOther (show 4*a+1≤x by omega) (by omega) p b.en
      exact (go p (by unfold D;omega) py (Box.upper s b q l' p py (Ne.symm ne))).reject ⟨p,d⟩
    by_cases w : aligned a k n P
    · by_cases h : x=3*a+1
      · subst x
        exact ((Box.fire s b (by omega) (by omega) pi (.inl ⟨w,by omega⟩)).flip
          (by unfold D;omega)).reject ⟨p,d⟩
      by_cases r : x<3*a+k+n
      · exact (Box.fire s b (by omega) (by omega) p (.inl ⟨w,r⟩)).reject ⟨p,d⟩
      by_cases e : x=4*a
      · subst x
        have u:=w.mp p
        exact ((go u (by unfold D;omega) p (Box.high s b (by omega) (by omega) u p (.inl rfl))).flip
          (by unfold D;omega)).reject ⟨p,d⟩
      have t : x=3*a+k+n:=by omega
      subst x
      exact (go p (by unfold D;omega) (w.mpr p)
        (Box.high s b (by omega) (by omega) p (w.mpr p) (.inl rfl))).reject ⟨p,d⟩
    obtain ⟨g,z,_⟩:=b.tag.resolve_left w
    by_cases h : x=3*a+1
    · subst x
      exact ((Box.fire s b (by omega) (by omega) z (.inr ⟨w,by omega⟩)).flip
        (by unfold D;omega)).reject ⟨p,d⟩
    by_cases r : x<3*a+(n-2)
    · exact (Box.fire s b (by omega) (by omega) p (.inr ⟨w,r⟩)).reject ⟨p,d⟩
    have ex : x≠3*a+(n-2):=by rintro rfl;exact g.slot p
    by_cases e : x=4*a
    · subst x
      have u:=g.cap n (by omega) (by omega)
      exact ((go u (by unfold D;omega) p (Box.high s b (by omega) (by omega) u p (.inr g.miss))).flip
        (by unfold D;omega)).reject ⟨p,d⟩
    exact (go p (by unfold D;omega) g.last
      (Box.high s b (by omega) (by omega) p g.last (.inr g.miss))).reject ⟨p,d⟩
#print axioms boxLoss
end
end Screen.Coast.GapPass
