import CrestPassShearTrack
import ZeroPassPaired
namespace Screen.DuoPass.FifthHigh
open Interval Layers Current.Wide.Arch Current.Wide.Arch.Profile Current.Wide.Arch.CrestRead Current.Wide.Arch.CrestPass Screen.Coast Screen.Coast.Narrow
noncomputable section
variable {a c k m i j x y z u v n t r b : Nat} {P Q : Board}
set_option maxRecDepth 5000
set_option maxHeartbeats 2000000
namespace Shear
structure Pad (a c k m i j : Nat) (P:Board) : Prop where
  l : 4≤j
  u : j≤m-3
  il : 2≤i
  iu : i<j
  f : Room a c (3*a) P
  q : ∀ z,z≤a → (P (3*a+z) ↔ z≠1 ∧ z≠i ∧ z≠j ∧ z≠k+m)
  top : ∀ z,P z → 4*a<z → 4*a+k+j<z ∧ z<5*a-1
  y : pop P (4*a+k+j+1) (5*a-1)%2=0

variable (s : Bounds a c k m) (h : Pad a c k m i j P)
include s h

theorem Pad.short : pop (CrestPass.hole a P) 1 (m-3+1)=3:=by
  have :=s.sum;have :=s.offset;have :=s.l;have :=s.w;have :=s.e
  have :=h.l;have :=h.u;have :=h.il;have :=h.iu
  rw [Rim.popAdd _ (j:=2) (by omega) (by omega),popSingle (x:=1)
    (by omega) (by omega) (fun p=>((h.q _ (by omega)).mp p).1 rfl) (by intros;omega),
    Incline.double (i:=i) (x:=j) (by omega) (by omega) (by omega) (by omega) (by omega)
      (by intro z l u;rw [CrestPass.hole,h.q _ (by omega)];omega)]

theorem Pad.layer : ZeroRead.Layer a c k m P:=by
  have :=s.sum;have :=s.offset;have :=s.l;have :=s.w;have :=s.e
  have :=h.l;have :=h.u;have :=h.il;have :=h.iu
  refine ⟨h.f,(h.q 0 (by omega)).mpr (by omega),
    fun z l u=>(h.q _ (by omega)).mpr (by omega),fun z p l=>by have :=h.top _ p l;omega,?_,?_⟩
  · rw [Rim.popAdd _ (j:=m-3+1) (by omega) (by omega),h.short s,
       popSingle (x:=k+m) (by omega) (by omega)
       (fun p=>((h.q _ (by omega)).mp p).2.2.2 rfl)
       (by intro z l u p;rw [CrestPass.hole,h.q _ (by omega)] at p;omega)]
  rw [Rim.popAdd _ (j:=4*a+k+j+1) (by omega) (by omega),pop0
    (by intro z l u p;have :=h.top _ p (by omega);omega),Nat.zero_add,
    Rim.popAdd _ (j:=5*a-1) (by omega) (by omega),
    pop0 (l:=5*a-1) (by intro z l u p;have :=h.top _ p (by omega);omega),Nat.add_zero]
  exact h.y

theorem Pad.last : ¬goodAt a c off P (3*a-1):=by
  have :=s.sum;have :=s.offset;have :=s.l;have :=s.w;have :=s.e
  have :=h.l;have :=h.u;have :=h.il;have :=h.iu
  let R:=duo a c P (3*a-1) (2*a+(m-2))
  have t (z) (l:z<m-2) : R (3*a+z) ↔ P (3*a+z):=by
    unfold R;rw [duo_eq];apply and_iff_left;unfold Gone D;omega
  rintro ⟨_,w⟩
  apply (Interval.recursion.mp w).2
  refine ⟨2*a+(m-2),⟨h.f.haveAt _ (by omega) (by omega),by unfold D;omega⟩,?_⟩
  apply ZeroRead.wipe (P:=R) s ((h.f.toReady.keep s.toSize (by omega)).keep s.toSize (by omega))
  · exact fun p=>((h.q _ (by omega)).mp p.1.1).1 rfl
  · exact (t 0 (by omega)).mpr (h.layer s).q0
  · intro z p;have :=h.top _ p.1.1;have t:=p.2;have q:=p.1.2;unfold D at t q;omega
  · intro z u;unfold R;rw [duo_eq,and_iff_right (h.f.haveAt _ (by omega) (by omega))]
    unfold Gone D;omega
  · intro z l u;unfold R;rw [duo_eq,h.q z (by omega)];unfold Gone D;omega
  unfold ZeroRead.shortfall
  rw [popEq (P:=CrestPass.hole a R) (Q:=CrestPass.hole a P)
    (fun z _ u=>not_congr (t _ (by omega))),h.short s]

theorem Pad.low (b:x≤3*a) : ¬goodAt a c off P x:=by
  have :=s.sum;have :=s.offset;have :=s.l;have :=s.w;have :=s.e
  have :=h.l;have :=h.u;have :=h.il;have :=h.iu
  have g:=h.layer s
  by_cases e:x=3*a
  · subst x
    refine (CoastPass.zero s.toSize s.e (b:=3*a+1) ⟨g.f.toReady,?_⟩ (by omega)).reject
    intro y l v;by_cases u : y<3*a
    · exact g.f.haveAt _ l u
    rw [show y=3*a by omega];exact g.q0
  by_cases z:x=3*a-1
  · subst x;exact h.last s
  by_cases v:2*a+k+2≤x
  · rw [show x=2*a+(k+(x-(2*a+k))) by omega]
    exact Narrow.Interior.low s g.f g.q0 (fun p=>((h.q _ (by omega)).mp p).1 rfl)
      (g.mid _ (by omega) (by omega)) (by omega) (by omega)
  let R:Board:=fun y=>P y ∧ y≤4*a
  have f:Room a c (3*a) R:=by
    refine ⟨⟨⟨fun _ p=>g.f.ok.1 _ p.1,?_⟩,fun y l u=>⟨g.f.gen y l u,by omega⟩⟩,
      fun y l u=>⟨g.f.haveAt y l u,by omega⟩⟩
    exact fun y p t d i r=>⟨g.f.ok.2 _ p.1 _ d i r,by have :=p.2;omega⟩
  have ch:Chart a c k m i j R:=⟨h.l,h.u,h.il,h.iu,f,⟨g.q0,by omega⟩,
    fun p=>((h.q _ (by omega)).mp p.1).1 rfl,⟨(h.q _ (by omega)).mpr (by omega),by omega⟩,
    fun j l u=>⟨g.mid _ l u,by omega⟩,⟨by rw [show 4*a=3*a+a by omega];exact (h.q _ (by omega)).mpr (by omega),by omega⟩,
    fun _ p=>p.2⟩
  have w:Loss _ _ off R:=ch.plain s (by intro z l u;unfold R;rw [h.q _ (by omega)];omega)
    (by intro z l u;unfold R;rw [h.q _ (by omega)];omega)
  have d : cut a c R x=cut a c P x:=by
    funext y;apply propext;refine ⟨fun t=>⟨t.1.1,t.2⟩,fun t=>⟨⟨t.1,?_⟩,t.2⟩⟩
    have :=h.top y t.1;have :=t.2;unfold D at this;omega
  exact fun t=>(Interval.recursion.mp w).2 ⟨x,⟨t.1,by omega⟩,by rw [d];exact t.2⟩

#print axioms Pad.low

end Shear
end
end Screen.DuoPass.FifthHigh
