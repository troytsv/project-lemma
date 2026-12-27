import FanFifthEndThree
import EdgeFifthShift
namespace Screen.DuoPass.FanFifth
open Interval Current.Wide.Arch
noncomputable section
variable {a c r m i j k u v x y : Nat} {P Q : Board}

open Coast
set_option maxHeartbeats 1200000
set_option maxRecDepth 5000

open Current.Wide.Arch.Profile Current.Wide.Arch.CrestRead Current.Wide.Arch.CrestPass
open EdgeFifth.Solo

theorem CurrentRow.arc (s : Bounds a c k m) (p : CurrentRow a c k m P)
    (l : 3≤i) (u : i<m) (o:i%2=1)
    (d : (i=3 ∧ m-1≤j ∧ j≤k+3) ∨ (i≤m-3 ∧ m<j ∧ j≤k) ∨
      (i≤m-3 ∧ k+(i-1)≤j ∧ j≤k+i) ∨ i=m-1 ∧ j=k+i) :
    Answer a c P (3*a+i) (3*a+j) := by
  have :=s.sum;have :=s.offset;have :=s.l;have :=s.w
  have b : i<j ∧ j<k+m := by omega
  let R:=Interval.duo a c P (3*a+i) (3*a+j)
  refine ⟨(p.q _ (by omega)).mpr (by omega),⟨(p.q _ (by omega)).mpr (by omega),by unfold D;omega⟩,
    Arc.loss s (P:=R) (i:=i) (j:=j) (v:=0)
      ⟨kept s.toSize p.f (by omega) (by omega),l,u,o,d,.inl rfl,?_,
      ⟨⟨p.tip,by unfold D;omega⟩,by unfold D;omega⟩,?_,?_⟩⟩
  · intro z v;unfold R Interval.duo cut
    rw [p.q _ v,show ¬D a c (3*a+i) (3*a+z) ↔ z≠i by unfold D;omega,
      show ¬D a c (3*a+j) (3*a+z) ↔ z≠j by unfold D;omega];omega
  · intro z t e
    have w:z≠4*a+2:=by rintro rfl;exact p.two t.1.1
    have h:=t.1.2;have q:=t.2;unfold D at h q
    by_cases g:z<4*a+k+2
    · omega
    have :=(p.cap _ (by omega)).mp t.1.1;omega
  intro z a' b' c'
  have e (y) (g:y<i) : R (4*a+y) ↔ P (4*a+y) := by
    unfold R;rw [duo_eq];apply and_iff_left;unfold Gone D;omega
  rw [e _ b',e _ (by omega),p.twin _ a' (by omega) c']

theorem CurrentRow.small (s : Bounds a c k m) (p : CurrentRow a c k m P)
    (q : P x) (b : x≤4*a) : ¬goodAt a c off P x := by
  have :=s.sum;have :=s.offset;have :=s.l;have :=s.w;have :=s.e
  by_cases t:x≤3*a
  · exact Narrow.allLow s p.f ((p.q 0 (by omega)).mpr (by omega)) ((p.q 1 (by omega)).mpr (by omega))
      ((p.q (k-1) (by omega)).mpr (by omega)) x t
  by_cases d:x=4*a
  · subst x;exact ((p.three s).flip (by unfold D;omega)).reject
  obtain ⟨z,rfl⟩:=Nat.exists_eq_add_of_le (by omega : 3*a≤x)
  have h:=(p.q z (by omega)).mp q
  by_cases r:z=1
  · subst z;exact (p.one s ((p.cap _ (Nat.le_refl _)).mpr (by omega)) (Nat.le_refl _)).reject
  by_cases v:z=2
  · subst z;exact (p.twoX s).reject
  by_cases g:z≤m-2
  · by_cases y:z%2=1
    · exact (p.arc s (by omega : 3≤z) (by omega) y (j:=m+1) (by omega)).reject
    exact ((p.shore s (i:=2) (j:=z) (by omega)).flip (by unfold D;omega)).reject
  by_cases w:z≤k+3
  · exact ((p.arc s (by omega : 3≤3) (by omega) (by omega) (j:=z) (by omega)).flip (by unfold D;omega)).reject
  by_cases a':z=k+(m-2)
  · exact ((p.shore s (i:=3) (j:=z) (by omega)).flip (by unfold D;omega)).reject
  by_cases o:(z-k)%2=1
  · exact ((p.arc s (by omega : 3≤z-k) (by omega) o (j:=z) (by omega)).flip (by unfold D;omega)).reject
  exact ((p.arc s (by omega : 3≤z-k+1) (by omega) (by omega) (j:=z) (by omega)).flip (by unfold D;omega)).reject
#print axioms CurrentRow.arc
#print axioms CurrentRow.small
end
end Screen.DuoPass.FanFifth
