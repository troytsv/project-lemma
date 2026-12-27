import CoastPassFootFree
namespace Screen.Coast
open Interval Layers Current.Wide.Arch
open Current.Wide.Arch.Profile Current.Wide.Arch.CrestRead Current.Wide.Arch.CrestPass
noncomputable section
variable {a c k n i j r x y z t b v : Nat} {P Q R : Board}
set_option maxHeartbeats 2400000
set_option maxRecDepth 5000
namespace Bay
open Narrow Shore Screen.DuoPass

theorem high (s:Bounds a c k n) (f:Room a c (4*a+1) P)
    (full:∀ t, 1≤t → t≤n → P (4*a+t))
    (x) (l:4*a-n≤x) (u:x≤4*a) : Answer a c P x (3*a+(n+1)) := by
  have :=s.sum;have :=s.offset;have :=s.l;have :=s.w;have :=s.e;have :=s.odd
  let R:=duo a c P x (3*a+(n+1))
  have g : Room a c (3*a) P:=⟨f.toReady,fun z l u=>f.haveAt _ l (by omega)⟩
  have q (j) (h:j≤a) : R (3*a+j) ↔ j≠n+1 ∧ 3*a+j≠x := by
    unfold R duo cut D
    rw [and_iff_right (f.haveAt (3*a+j) (by omega) (by omega))];omega
  have t (j) (l:1≤j) (u:j≤n) : R (4*a+j) :=
    ⟨⟨full j l u,by unfold D;omega⟩,by unfold D;omega⟩
  have w:=f.haveAt (3*a+(n+1)) (by omega) (by omega)
  have px:=f.haveAt x (by omega) (by omega)
  have cap (z) (p:R z) : z≤4*a+n :=by
    have d:=p.1.2;have e:=p.2;unfold D at d e;omega
  have kept:Room a c (3*a) R:=CrestPass.kept s.toSize g (by omega) (by omega)
  have q0:R (3*a):=(q 0 (by omega)).mpr (by omega)
  have q1:=(q 1 (by omega)).mpr (by omega)
  have d : Narrow.even a R:=by
    refine Narrow.two (by omega) u (by omega) (by omega) px w (by omega) ?_ c
    unfold Narrow.even
    rw [pop0 (by intro j l u p;exact p (f.haveAt _ (by omega) (by omega)))]
  have pair : Strand.twinned n (4*a) R :=fun _ l u _=>iff_of_true (t _ l (by omega)) (t _ (by omega) (by omega))
  refine ⟨px,⟨w,by unfold D;omega⟩,?_⟩
  by_cases b:4*a-1≤x
  · refine Strand.Rack.loss (P:=R) s ⟨⟨kept,q0,?_,?_,?_⟩,q1,d,cap,pair⟩
    · intro j l u;rw [q _ (by omega)];omega
    · rw [show 4*a=3*a+a by omega,q _ (by omega),q _ (by omega)];omega
    intro i l u o;rw [q _ (by omega),q _ (by omega)];omega
  refine Narrow.xMatch (P:=R) s kept q0 q1 ?_ (fun _ p=>by have :=cap _ p;omega)
    (Strand.twinned_even s pair) d ?_
  · rw [Nat.add_assoc,show 4*a=3*a+a by omega,q _ (by omega),q _ (by omega)];omega
  apply CrestPass.maxTwo (i:=n+1) (j:=n+1)
  intro z l u h;unfold CrestPass.hole at h;rw [q _ (by omega)] at h;omega

theorem clipped (s:Bounds a c k n) (f:Room a c (4*a+1) P)
    (l:4*a-n≤x) (u:x<4*a-1)
    (e:pop P (4*a+1) (4*a+n)%2=0) : Answer a c P x (3*a+n) := by
  have :=s.sum;have :=s.offset;have :=s.l;have :=s.w;have :=s.e;have :=s.odd
  let R:=duo a c P x (3*a+n)
  have g : Room a c (3*a) P:=⟨f.toReady,fun z l u=>f.haveAt _ l (by omega)⟩
  have q (j) (h:j≤a) : R (3*a+j) ↔ j≠n ∧ 3*a+j≠x := by
    unfold R duo cut D
    rw [and_iff_right (f.haveAt (3*a+j) (by omega) (by omega))];omega
  have w:=f.haveAt (3*a+n) (by omega) (by omega)
  have px:=f.haveAt x (by omega) (by omega)
  have cap (z) (p:R z) : z<4*a+n :=by
    have d:=p.1.2;have e:=p.2;unfold D at d e;omega
  have kept:Room a c (3*a) R:=CrestPass.kept s.toSize g (by omega) (by omega)
  have q0:R (3*a):=(q 0 (by omega)).mpr (by omega)
  have q1:=(q 1 (by omega)).mpr (by omega)
  refine ⟨px,⟨w,by unfold D;omega⟩,Narrow.xMatch (P:=R) s kept q0 q1 ?_
    (fun _ p=>by have :=cap _ p;omega) ?_ (Narrow.two (by omega) (by omega) (by omega)
      (by omega) px w (by omega) ?_ c) ?_⟩
  · rw [Nat.add_assoc,show 4*a=3*a+a by omega,q _ (by omega),q _ (by omega)];omega
  · rw [grow _ (by omega),bit0 (fun p=>Nat.lt_irrefl _ (cap _ p)),Nat.add_zero,popEq (Q:=P)]
    · exact e
    intro z l u;exact ⟨fun g=>g.1.1,fun t=>⟨⟨t,by unfold D;omega⟩,by unfold D;omega⟩⟩
  · unfold Narrow.even;rw [pop0 (by intro j l u p;exact p (f.haveAt _ (by omega) (by omega)))]
  apply CrestPass.maxTwo (i:=n+1) (j:=n+1)
  intro z l u h;unfold CrestPass.hole at h;rw [q _ (by omega)] at h;omega

#print axioms high
#print axioms clipped
end Bay
end
end Screen.Coast
