import CrestPassNoneFrame
import DuoPassYRise
namespace Screen.Coast
open Interval Layers Current.Wide.Arch Current.Wide.Arch.CrestPass
noncomputable section
variable {a c k m i j x y z b : Nat} {P Q : Board}
set_option maxHeartbeats 1600000
set_option maxRecDepth 4500
namespace Slack
variable (s : Bounds a c k m) (B : Frame a c k m P)
include s B

omit s in
theorem startRoom : Room a c (3*a) P :=
  ⟨B.f.toReady,fun _ l u=>B.f.haveAt _ l (by omega)⟩

theorem firstPair : Answer a c P (3*a+2) (5*a+1) := by
  have :=s.sum;have :=s.offset;have :=s.l;have :=s.w;have :=s.e
  let R:=duo a c P (3*a+2) (5*a+1)
  have q (z) (l:3*a≤z) (u:z≤4*a) (d:z≠3*a+2): R z :=
    ⟨⟨B.f.haveAt _ (by omega) (by omega),by unfold D;omega⟩,by unfold D;omega⟩
  have cap(z) (p:R z) : z≤4*a+1 ∨ (4*a+k+3≤z ∧ z<5*a) := by
    have h:=p.1.2;have g:=p.2;unfold D at h g
    have t:z≠5*a:=by intro h;subst z;exact B.zero p.1.1
    omega
  have small(z) (l:4*a+k+3≤z) (u:z<5*a) : R z ↔ z≠4*a+k+3 := by
    unfold R duo cut;rw [B.row _ (by omega) u,and_iff_left (by unfold D;omega),
      and_iff_left (by unfold D;omega)]
  have pairs:DuoPass.Y.Pairs a k m R := by
    refine ⟨?_,?_,fun i l u=>q _ (by omega) (by omega) (by omega)⟩
    · intro j l u _;apply iff_of_true <;>exact q _ (by omega) (by omega) (by omega)
    intro j l u _;apply iff_of_true <;>exact q _ (by omega) (by omega) (by omega)
  refine ⟨B.f.haveAt _ (by omega) (by omega),⟨B.one,by unfold D;omega⟩,
      DuoPass.Y.odd (P:=R) s (CrestPass.kept s.toSize (startRoom B) (by omega) (by omega))
      (q _ (by omega) (by omega) (by omega)) (q _ (by omega) (by omega) (by omega))
      (fun p=>p.1.2 (.inl rfl)) cap
      ⟨⟨(B.row _ (by omega) (by omega)).mpr (by omega),by unfold D;omega⟩,by unfold D;omega⟩ pairs ?_⟩
  rw [Rim.popAdd _ (j:=4*a+k+4) (by omega) (by omega),
    pop0 (by intro z l u p;have :=(small z l (by omega)).mp p;omega),
    popfull (by intro z l u;exact (small z (by omega) u).mpr (by omega))]
  omega

theorem evenP (l:4≤i) (u:i≤m) (e:i%2=0) :
    Answer a c P (3*a+i) (3*a+1) := by
  have :=s.sum;have :=s.offset;have :=s.l;have :=s.w;have :=s.e
  let R:=duo a c P (3*a+i) (3*a+1)
  let Q : Board:=fun z=>R z ∧ z≤4*a
  let W : Board:=fun z=>R z ∧ 4*a<z
  have f : Room a c (3*a) R:=CrestPass.kept s.toSize (startRoom B) (by omega) (by omega)
  have core:DuoPass.Y.Core a c m i Q := by
    refine ⟨⟨⟨⟨fun _ p=>f.ok.1 _ p.1,fun z p x g b d=>⟨f.ok.2 _ p.1 _ g b d,by have :=p.2;omega⟩⟩,
      fun z l u=>⟨f.gen _ l u,by omega⟩⟩,fun z l u=>⟨f.haveAt _ l u,by omega⟩⟩,
      by omega,u,?_,⟨⟨⟨B.f.haveAt _ (by omega) (by omega),by unfold D;omega⟩,by unfold D;omega⟩,Nat.le_refl _⟩,
      fun _ p=>p.2⟩
    intro j h;unfold Q R duo cut;rw [and_iff_right (B.f.haveAt _ (by omega) (by omega))]
    unfold D;omega
  have g : DuoPass.inside (4*a+k+i+1) (5*a) W := by
    rintro z ⟨p,v⟩
    have h:=p.1.2;have r:=p.2;unfold D at h r
    have t:z≠5*a:=by intro h;subst z;exact B.zero p.1.1
    omega
  have w:pop W (4*a+k+i+1) (5*a)%2=0 := by
    rw [popfull (by
      intro z l u
      exact ⟨⟨⟨(B.row _ (by omega) u).mpr (by omega),by unfold D;omega⟩,by unfold D;omega⟩,by omega⟩)]
    omega
  have eq : DuoPass.augment Q W=R := by
    funext z;apply propext
    refine ⟨fun p=>p.elim And.left And.left,fun p=>?_⟩
    by_cases v:z≤4*a
    · exact .inl ⟨p,v⟩
    exact .inr ⟨p,by omega⟩
  apply B.f.pairOn (by omega) (by omega) (by omega) (by omega) (by unfold D;omega)
  have h:=DuoPass.Y.rise s core g w
  rwa [eq] at h

#print axioms firstPair
#print axioms evenP

end Slack
end
end Screen.Coast
