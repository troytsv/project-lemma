import GapPassFrontPair
namespace Screen.Coast.GapPass
open Interval Current.Wide.Arch Current.Wide.Arch.Profile Current.Wide.Arch.CrestRead
noncomputable section
variable {a c k n m r i j t x y z : Nat} {P R : Board}
set_option maxHeartbeats 3400000
set_option maxRecDepth 5000

open CrestPass

open Narrow
namespace Solo


theorem oneAbove (l : 3*a<x) (u : x≤4*a) (p : P x) (r : 4*a<y)
    (hs : pop (CrestPass.hole a P) 1 (a+1)%2=1) (c : Nat) :
    pop (CrestPass.hole a (duo a c P x y)) 1 (a+1)%2=0 := by
  rw [popEq (Q:=CrestPass.hole a (cut a c P x)),←toggle l u p c]
  · omega
  intro z l u;exact not_congr (and_iff_left (by unfold D;omega))

theorem Single.cross (s : Bounds a c k n) (h : Single a c k n i t P)
    (l : 3*a+t≤x) (u : x≤3*a+k+t) (p : P x)
    (r : 4*a+i≤y) (v : y<4*a+t) (q : P y) : Answer a c P x y := by
  have :=s.sum;have :=s.offset;have :=s.l;have :=s.w;have :=s.e;have :=h.g;have :=h.u;have :=h.l
  refine ⟨p,⟨q,by unfold D;omega⟩,xEven s (CrestPass.kept s.toSize h.f (by omega) (by omega))
    ⟨⟨h.q s 0 (by omega),by unfold D;omega⟩,by unfold D;omega⟩
    ⟨⟨h.q s 1 (by omega),by unfold D;omega⟩,by unfold D;omega⟩ ?_ ?_
    (oneAbove (by omega) (by omega) p (by omega) h.hs c) ?_⟩
  · intro z b;have :=h.cap z b.1.1;have d:=b.1.2;unfold D at d;omega
  · have d:=popDrop (Q:=duo a c P x y) (by omega : 4*a+2≤y) (by omega : y<4*a+n+1) q (by
      intro z b w;exact ⟨fun p=>⟨p.1.1,by have :=p.2;unfold D at this;omega⟩,fun p=>by
        have :=h.cap z p.1;exact ⟨⟨p.1,by unfold D;omega⟩,by unfold D;omega⟩⟩)
    have :=h.odd;omega
  apply maxTwo (i:=x-3*a) (j:=x-3*a)
  intro z az b g
  by_cases e : z=x-3*a
  · exact .inl e
  exact False.elim (g ⟨⟨h.mid s _ (by omega) (by omega),by unfold D;omega⟩,by unfold D;omega⟩)

theorem Single.lowReply (s : Bounds a c k n) (h : Single a c k n i t P)
    (l : 3*a<x) (u : x≤3*a+i) (p : P x)
    (q : x≠3*a+1 ∨ (P (4*a) ↔ P (3*a+k+n))) :
    Answer a c P x (4*a+k+t) := by
  have :=s.sum;have :=s.offset;have :=s.l;have :=s.w;have :=s.e;have :=h.g;have :=h.u;have :=h.l
  refine ⟨p,⟨h.high,by unfold D;omega⟩,Narrow.bare s (CrestPass.kept s.toSize h.f (by omega) (by omega))
    ⟨⟨h.q s 0 (by omega),by unfold D;omega⟩,by unfold D;omega⟩ ?_ ?_
    (oneAbove l (by omega) p (by omega) h.hs c) ?_⟩
  · intro z b;have :=h.cap z b.1.1;have d:=b.1.2;have v:=b.2;unfold D at d v;omega
  · rcases q with q|q
    · exact .inl ⟨⟨h.q s 1 (by omega),by unfold D;omega⟩,by unfold D;omega⟩
    exact .inr ⟨fun b=>⟨⟨q.mp b.1.1,by unfold D;omega⟩,by unfold D;omega⟩,
      fun b=>⟨⟨q.mpr b.1.1,by unfold D;omega⟩,by unfold D;omega⟩⟩
  rw [pop0 (by intro z l u b;exact b ⟨⟨h.mid s _ (by omega) (by omega),
    by unfold D;omega⟩,by unfold D;omega⟩)]
  omega

#print axioms Single.lowReply
#print axioms Single.cross
end Solo
end
end Screen.Coast.GapPass
