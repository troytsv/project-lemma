import CrestPassMidLand
namespace Screen.DuoPass.Middle
open Interval Layers Current.Wide.Arch Current.Wide.Arch.CrestPass Screen.Coast
noncomputable section
variable {a c k m i j x y z u v : Nat} {P Q : Board}
set_option maxRecDepth 5000
set_option maxHeartbeats 1900000
variable (s : Bounds a c k m) (h : Land a c k m P)
include s h

theorem Land.high (l:4*a-m≤x) (u:x<4*a-1)
    (r : P (4*a+m) ∨ left a (m+1) P%2=0) : ¬goodAt a c off P x := by
  have :=s.sum;have :=s.offset;have :=s.l;have :=s.w;have :=s.e
  by_cases e:left a (m+1) P%2=0
  · exact (h.cutRight s (y:=3*a+(m+1)) (by omega) (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega) (by intro;intro;intro;unfold D;omega) e).reject
  have g:=r.resolve_right e
  have ev:left a m P%2=0:=by
    unfold left at *
    rw [←Nat.add_assoc,grow _ (by omega),bit1 g] at e
    omega
  exact (h.cutRight s (y:=3*a+m) (by omega) (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega) (by intro;intro;intro;unfold D;omega) ev).reject

theorem Land.early (l:1≤i) (u:i≤m) (e:left a i P%2=0) :
    Answer a c P (3*a+i) (3*a+(m+2)) := by
  have :=s.sum;have :=s.offset;have :=s.l;have :=s.w;have :=s.e
  exact h.cutRight s (by omega) (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega) (by intro;intro;intro;unfold D;omega) e

theorem Land.right (l:2≤i) (u:i≤m) (e:tail a k i P%2=0) :
    Answer a c P (3*a+i) (3*a+1) := by
  have :=s.sum;have :=s.offset;have :=s.l;have :=s.w;have :=s.e
  let R:=duo a c P (3*a+i) (3*a+1)
  let Q : Board:=fun z=>R z ∧ z≤4*a
  let W : Board:=fun z=>R z ∧ 4*a<z
  have f : Room a c (3*a) R:=CrestPass.kept s.toSize h.room (by omega) (by omega)
  have core:Y.Core a c m i Q := by
    refine ⟨⟨⟨⟨fun _ p=>f.ok.1 _ p.1,fun z p x g b d=>⟨f.ok.2 _ p.1 _ g b d,by have :=p.2;omega⟩⟩,
      fun z l u=>⟨f.gen _ l u,by omega⟩⟩,fun z l u=>⟨f.haveAt _ l u,by omega⟩⟩,
      l,u,?_,⟨⟨⟨h.f.haveAt _ (by omega) (by omega),by unfold D;omega⟩,by unfold D;omega⟩,Nat.le_refl _⟩,
      fun _ p=>p.2⟩
    intro j b;unfold Q R duo cut;rw [and_iff_right (h.f.haveAt _ (by omega) (by omega))]
    unfold D;omega
  have g : inside (4*a+k+i+1) (5*a+1) W := by
    rintro z ⟨p,v⟩;have h:=p.1.2;have r:=p.2;unfold D at h r;omega
  have w:pop W (4*a+k+i+1) (5*a+1)%2=0 := by
    rw [popEq (Q:=P)]
    · exact e
    intro z l u;exact ⟨fun p=>p.1.1.1,fun p=>⟨⟨⟨p,by unfold D;omega⟩,by unfold D;omega⟩,by omega⟩⟩
  have eq : augment Q W=R := by
    funext z;apply propext
    refine ⟨fun p=>p.elim And.left And.left,fun p=>?_⟩
    by_cases v:z≤4*a
    · exact .inl ⟨p,v⟩
    exact .inr ⟨p,by omega⟩
  apply h.f.pairOn (by omega) (by omega) (by omega) (by omega) (by unfold D;omega)
  have t:=Y.risePlus s core g w
  rwa [eq] at t

#print axioms Land.early
#print axioms Land.high
#print axioms Land.right

end
end Screen.DuoPass.Middle
