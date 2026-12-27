import TiltNestSpot
namespace Screen.DuoPass.FifthHigh
open Interval Layers Current.Wide.Arch
open Current.Wide.Arch.Profile Current.Wide.Arch.CrestRead Current.Wide.Arch.CrestPass
noncomputable section
namespace Croft
open UpperShelf
open Screen.Coast
variable {a c k m n r i j h g l t u v x y z b : Nat} {P Q R : Board}
set_option maxRecDepth 5000
set_option maxHeartbeats 4200000



theorem Garden.topMove (s : Bounds a c k m) (u : Garden a c k m b g h h P) :
    Answer a c P (2*a+(k+h)) (3*a+(m+1)) := by
  have :=s.sum;have :=s.offset;have :=s.l;have :=s.w;have :=s.e
  have :=u.l;have :=u.ge;have :=u.le;have :=u.top;have :=u.hE;have :=u.tE;have :=u.gO
  let R := duo a c P (2*a+(k+h)) (3*a+(m+1))
  have d (z) (r : z<a) : R (2*a+z) ↔ z<k+h := by
    simp only [R,duo,cut,D,u.d z r];omega
  have q (z) (r : z≤k) : R (3*a+z) ↔ (z=0 ∨ b<z ∧ z≠g) ∧ z≠m+1 := by
    simp only [R,duo,cut,D,u.q z r];omega
  have f : Ready a c R := (u.f.keep s.toSize (by omega : 2*a≤2*a+(k+h))).keep s.toSize (by omega)
  have cap : ∀ z, R z → z<4*a := by
    intro z p;by_cases l:z<4*a
    · exact l
    have :=u.cap _ p.1.1 (by omega);exact False.elim (p.2 (by unfold D;omega))
  have tip' : Profile.tip a R=Profile.right := by
    simp only [Profile.tip,Profile.right,Tip.mk.injEq,onB,offB]
    exact ⟨(d 0 (by omega)).mpr (by omega),(q 0 (by omega)).mpr (by omega),
      fun p=>by have :=cap _ p;omega⟩
  have edge : Edge a k m R Profile.both Profile.both lit := by
    have :=u.clear
    intro i l r;split
    · rw [slotBoth,d _ (by omega),q _ (by omega)];omega
    split
    · rw [slotLit,d _ (by omega),q _ (by omega)];omega
    rw [slotBoth,d _ (by omega),q _ (by omega)];omega
  have suffix (i) (l : h≤i) (r : i≤m) : joint a k R i=lost true := by
    have :=u.clear
    have y : ¬R (3*a+k+i) := by intro p;exact p.1.2 (by unfold D;omega)
    have z : ¬R (2*a+k+i) := by rw [Nat.add_assoc,d _ (by omega)];omega
    rw [joint,onB.mpr ((q i (by omega)).mpr (by omega)),
      onB.mpr ((d i (by omega)).mpr (by omega)),offB.mpr y,offB.mpr z];rfl
  refine ⟨(u.d _ (by omega)).mpr (by omega),⟨u.highQ _ (by omega) (by omega),by unfold D;omega⟩,?_⟩
  obtain ⟨n,hn⟩ : ∃ n,3+2*n+3=m := ⟨(m-6)/2,by omega⟩
  obtain ⟨r,hr⟩ : ∃ r,4+2*(r+1)=h := ⟨(h-6)/2,by omega⟩
  apply (transfer s f cap tip' edge (s':=12) (d:=16) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) hn).mpr
  have w := suffix (4+2*(r+1)) (by omega) (by omega)
  rw [clip (F:=joint a k R) (x:=16) n (r+1) (by simp) (by omega) (fun _ l r=>suffix _ (by omega) (by omega))
    (.inr (.inr (.inr w))),w]
  refine spotTop r u.width u.clear u.gO (by omega) ?_
  intro i l z
  have y : R (3*a+k+i) :=
    ⟨⟨(u.hh _ l (by omega)).mpr (by omega),by unfold D;omega⟩,by unfold D;omega⟩
  have v : R (2*a+k+i) := by rw [Nat.add_assoc,d _ (by omega)];omega
  rw [joint,onB.mpr ((d i (by omega)).mpr (by omega)),onB.mpr y,onB.mpr v]
  split
  · rw [offB.mpr (by rw [q _ (by omega)];omega)];rfl
  rw [onB.mpr ((q _ (by omega)).mpr (by omega))];rfl
#print axioms Garden.topMove

end Croft
end
end Screen.DuoPass.FifthHigh

