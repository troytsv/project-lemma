import CoastPassPocketSplit
namespace Screen.Coast
open Interval Layers Current.Wide.Arch
open Current.Wide.Arch.Profile Current.Wide.Arch.CrestRead Current.Wide.Arch.CrestPass
noncomputable section
variable {a c k n i j r x y z t b v : Nat} {P Q R : Board}
set_option maxHeartbeats 2400000
set_option maxRecDepth 5000
namespace Bay
open Narrow Shore Screen.DuoPass
variable (s : Bounds a c k n) (h : Pocket a c k n i j r P)
include s h

theorem Pocket.endQ (d:j=n-1) :
    Answer a c P (3*a+(n-1)) (5*a+1) := by
  have :=s.sum;have :=s.offset;have :=s.l;have :=s.w;have :=s.e;have :=s.odd
  have :=h.idx;have :=h.gap
  have e:i%2=0:=by omega
  let T:=duo a c P (3*a+(n-1)) (5*a+1)
  refine ⟨h.f.haveAt _ (by omega) (by omega),⟨h.b e _ (by omega) (by omega),by unfold D;omega⟩,
    Wing.BPos.Arc.loss (P:=T) (i:=i) s
      (CrestPass.kept s.toSize (h.foot s).room (by omega) (by omega)) (by omega) (by omega)
      ?_ ?_ (fun _ p=>h.cap _ p.1.1) ?_⟩
  · intro z u
    unfold T duo cut D;rw [and_iff_right (h.f.haveAt (3*a+z) (by omega) (by omega))];omega
  · intro z l u;unfold T duo cut D
    by_cases b:z=4*a
    · rw [and_iff_right (h.f.haveAt _ (by omega) (by omega))];omega
    rw [h.top z (by omega) u];omega
  rw [Tandem.stripCount T (by omega:5*a+1≤5*a+2) (by omega:5*a+2≤5*a+i) (by omega)]
  · omega
  intro z l u;unfold T duo cut D
  exact ⟨by intro g;omega,fun g=>⟨⟨h.b e _ (by omega) u,by omega⟩,by omega⟩⟩

theorem Pocket.arc (l:2≤x) (u:x≤i) (e:x%2=0) (g:r≤k+x) :
    Answer a c P (3*a+x) (5*a+1) := by
  have :=s.sum;have :=s.offset;have :=s.l;have :=s.w;have :=s.e;have :=s.odd
  have :=h.idx;have :=h.gap
  have b:i%2=0:=by omega
  refine pArc (j:=j) s h.f l (by omega) e ?_ h.idx.2.2 ?_
    (h.b b _ (by omega) (by omega)) ?_
  · intro z l u;rw [h.top _ l (by omega)];omega
  · intro z l u;rw [h.top _ (by omega) u];omega
  rw [popfull (fun _ l u=>h.b b _ (by omega) (by omega))];omega

theorem Pocket.first (l:1≤x) (u:x≤n) : ¬goodAt a c off P (3*a+x) := by
  have :=s.sum;have :=s.offset;have :=s.l;have :=s.w;have :=s.e;have :=s.odd
  have :=h.idx;have :=h.gap
  by_cases w:x≤i
  · by_cases o:x%2=1
    · exact fun q=>pOdd s h.f (fun z p=>by have :=h.cap _ p;omega)
        (fun z l u=>(h.top _ l (by omega)).mpr (by omega)) l u o q.2
    by_cases g:r≤k+x
    · exact (h.arc s (by omega) w (by omega) g).reject
    apply (Cross.firstReply s h.f (by omega:2≤x) u ?_).reject
    rw [grow _ (by omega),bit0 (by rw [h.top _ (by omega) (by omega)];omega)]
    have :=twoHoles (P:=P) (by omega:4*a+k+x+1≤4*a+r) (by omega:4*a+r<4*a+k+j)
      (by omega:4*a+k+j<5*a) (by intro z l u;rw [h.top _ (by omega) (by omega)];omega)
    omega
  by_cases b:x=n
  · apply (Cross.firstReply s h.f (by omega:2≤x) u ?_).reject
    rw [pop0 (by intro z l u;rw [h.top _ (by omega) (by omega)];omega)]
  by_cases v:x%2=0
  · exact (h.split s (by omega) (by omega) v).reject
  by_cases g:x=j
  · rw [show x=n-1 by omega];exact (h.endQ s (by omega)).reject
  apply (Cross.firstReply s h.f (by omega:2≤x) u ?_).reject
  rw [holeCount (P:=P) (i:=4*a+k+j) (by omega:4*a+k+x+1≤5*a) (by omega) (by omega)
    (by intro z l u;rw [h.top _ (by omega) (by omega)];omega)]
  split <;>omega

#print axioms Pocket.endQ
#print axioms Pocket.first
end Bay
end
end Screen.Coast
