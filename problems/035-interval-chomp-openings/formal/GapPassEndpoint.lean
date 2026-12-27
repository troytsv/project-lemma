import GapPassInner
namespace Screen.Coast.GapPass
open Interval Current.Wide.Arch Current.Wide.Arch.Profile Current.Wide.Arch.CrestRead
noncomputable section
variable {a c k n m r i j t x y z : Nat} {P R : Board}
set_option maxHeartbeats 1200000
set_option maxRecDepth 5000

open CrestPass

variable (s : Bounds a c k n) (p : Lag a c k n i P)
include s p
theorem Lag.endOff (b:¬P (5*a+1)) : Answer a c P (3*a+n) (3*a+2) := by
  have :=s.sum;have :=s.offset;have :=s.l;have :=s.w;have :=s.e
  have :=p.idx
  let T:=duo a c P (3*a+n) (3*a+2)
  have q (z) (e:z≤a) : T (3*a+z) ↔ z≠i ∧ z≠n ∧ z≠2 := by
    unfold T duo cut D;rw [p.q _ e];omega
  refine ⟨(p.q _ (by omega)).mpr (by omega),⟨(p.q _ (by omega)).mpr (by omega),by unfold D;omega⟩,
    stable (P:=T) s (v:=false) ⟨CrestPass.kept s.toSize p.f (by omega) (by omega),
      (q 0 (by omega)).mpr (by omega),(q 1 (by omega)).mpr (by omega),
      mt (q 2 (by omega)).mp (by omega),mt (q n (by omega)).mp (by omega),
      fun _ l u=>(q _ (by omega)).mpr (by omega),by simp,?_,?_⟩⟩
  · have d:=popDrop (P:=fun _=>True) (Q:=row a T) (by omega : 3≤i) (by omega : i<n)
      trivial (by intro z l u;unfold row;rw [q z (by omega),true_and];omega)
    rw [popfull (P:=fun _=>True) (fun _ _ _=>trivial)] at d
    change _=0;omega
  intro z
  unfold T duo cut D
  by_cases v:z<a
  · rw [p.top z v];omega
  by_cases e:z=a
  · rw [e,show 4*a+a=5*a by omega]
    exact iff_of_true ⟨⟨p.b,by omega⟩,by omega⟩ (by omega)
  apply iff_of_false _ (by simp only [Bool.false_eq_true,and_false,or_false];omega)
  intro h;have :=p.cap _ h.1.1
  exact b ((show 4*a+z=5*a+1 by omega) ▸ h.1.1)

theorem Lag.endOn (b:P (5*a+1)) (l:5*a+2≤x) (u:x<5*a+i) (px:P x) :
    Answer a c P (3*a+n) x := by
  have :=s.sum;have :=s.offset;have :=s.l;have :=s.w;have :=s.e
  have :=p.idx
  let T:=duo a c P (3*a+n) x
  refine ⟨(p.q _ (by omega)).mpr (by omega),⟨px,by unfold D;omega⟩,
    Rail.strong s (P:=T) (i:=i) (j:=0)
      ⟨CrestPass.kept s.toSize p.f (by omega) (by omega),by omega,
        by intro z v;unfold T duo cut D;rw [p.q z v];omega,
        ⟨⟨(p.top _ (by omega)).mpr (by omega),by unfold D;omega⟩,by unfold D;omega⟩,
        ⟨⟨p.b,by unfold D;omega⟩,by unfold D;omega⟩,
        ⟨⟨b,by unfold D;omega⟩,by unfold D;omega⟩,?_,?_,?_⟩⟩
  · intro z h;have :=Lag.bound s p h.1.1;unfold T duo cut D at h;omega
  · rw [Narrow.Tandem.stripCount T (by omega : 4*a+2≤4*a+2) (by omega : 4*a+2≤4*a+i)
      (by omega) (by intro z j w;unfold T duo cut D;rw [Lag.upper p (by omega) (by omega)];omega)];omega
  have g:=p.be
  rw [Rim.popAdd _ (j:=5*a+2) (by omega) (by omega),
      popSingle (x:=5*a+1) (by omega) (by omega) b (by intro z l u _;omega)] at g
  have d:=popDrop (P:=P) (Q:=T) l u px (by
    intro z j w
    exact ⟨fun h=>⟨h.1.1,fun e=>h.2 (.inl e.symm)⟩,
      fun h=>⟨⟨h.1,by unfold D;omega⟩,by unfold D;omega⟩⟩)
  rw [Rim.popAdd _ (j:=5*a+i) (by omega) (by omega),
      pop0 (l:=5*a+i) (by intro z j w h;have :=p.cap z h.1.1;omega)];omega

#print axioms Lag.endOff
#print axioms Lag.endOn
end
end Screen.Coast.GapPass
