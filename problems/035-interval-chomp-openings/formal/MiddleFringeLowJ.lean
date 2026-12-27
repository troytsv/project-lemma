import MiddleFringeLowJClose

namespace Screen.Coast
open Interval Current.Wide.Arch Screen.DuoPass Screen.DuoPass.FanFifth
noncomputable section
variable {a c k m x y z i j t v : Nat} {P Q : Board}
set_option maxHeartbeats 1400000
set_option maxRecDepth 5000
open Current.Wide.Arch.Profile Current.Wide.Arch.CrestRead Current.Wide.Arch.CrestPass
open Screen.DuoPass.EdgeFifth.Solo

theorem smallShear (s : Bounds a c k m) (b : i=m-1 ∨ i=m-2) (d : j=2 ∨ j=4)
    (f : Room a c (4*a-1) P)
    (top : ∀ z,4*a-1≤z → (P z ↔ z<5*a-1 ∧ z≠4*a-1 ∧ z≠4*a+2 ∧ z≠4*a+i ∧ z≠4*a+k+j)) :
    ¬Loss a c off P := by
  have :=s.sum;have :=s.offset;have :=s.l;have :=s.w;have :=s.e;have :=s.odd
  let x:=if i=m-1 then m else m-3
  have bx : i=m-1 ∧ x=m ∨ i=m-2 ∧ x=m-3 := by unfold x;split <;>omega
  let R:=cut a c P (4*a+x)
  have op : P (4*a+x) := (top _ (by omega)).mpr (by omega)
  have hi (z) (l:4*a-1≤z) :
      R z ↔ z<5*a-1 ∧ z≠4*a-1 ∧ z≠4*a+2 ∧ z≠4*a+i ∧ z≠4*a+k+j ∧ z≠4*a+x := by
    unfold R cut D;rw [top z l];omega
  have r : Room a c (3*a) R := by
    refine ⟨f.toReady.keep s.toSize (by omega),?_⟩
    exact fun z l u=>⟨f.haveAt _ l (by omega),by unfold D;omega⟩
  have q (z) (l:z≤a) : R (3*a+z) ↔ z≠k+m := by
    by_cases e:3*a+z<4*a-1
    · exact iff_of_true ⟨f.haveAt _ (by omega) e,by unfold D;omega⟩ (by omega)
    rw [hi _ (by omega)];omega
  have tip := (hi (4*a+1) (by omega)).mpr (by omega)
  have two : ¬R (4*a+2) := by rw [hi _ (by omega)];omega
  have twin (z) (l:3≤z) (u:z<m) (o:z%2=1) : R (4*a+z) ↔ R (4*a+(z+1)) := by
    rw [hi _ (by omega),hi _ (by omega)];omega
  have mid : pop R (4*a+m+1) (4*a+k+2)%2=0 := by
    rw [popfull (by intro z l u;rw [hi _ (by omega)];omega)];omega
  intro bad
  refine (recursion.mp bad).2 ⟨4*a+x,op,?_⟩
  rcases d with rfl|rfl
  · refine LowJ.Slice.loss s (P:=R) ⟨r,q,tip,two,twin,mid,?_⟩
    intro z l;rw [hi _ (by omega)];omega
  refine CurrentRow.loss s (P:=R) ⟨r,q,tip,two,twin,mid,?_⟩
  intro z l;rw [hi _ (by omega)];omega
#print axioms smallShear
end
end Screen.Coast
