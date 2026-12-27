import FanFifthETriRow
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

theorem Tri.arc (s : Bounds a c k m) (p : Tri a c k m P)
    (l : 3≤i) (u : i<m) (o:i%2=1)
    (d : (i=3 ∧ m-1≤j ∧ j≤k+3) ∨ (i≤m-3 ∧ m<j ∧ j≤k) ∨
      (i≤m-3 ∧ k+(i-1)≤j ∧ j≤k+i)) :
    Answer a c P (3*a+i) (3*a+j) := by
  have :=s.sum;have :=s.offset;have :=s.l;have :=s.w
  have b : i<j ∧ j<k+m := by omega
  let R:=Interval.duo a c P (3*a+i) (3*a+j)
  refine ⟨(p.q _ (by omega)).mpr (by omega),⟨(p.q _ (by omega)).mpr (by omega),by unfold D;omega⟩,
    Arc.loss s (P:=R) (i:=i) (j:=j) (v:=0)
      ⟨kept s.toSize p.f (by omega) (by omega),l,u,o,by omega,.inl rfl,?_,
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

open FifthHigh
theorem Tri.shore (s : Bounds a c k m) (p : Tri a c k m P)
    (v : i=2 ∧ 4≤j ∧ j≤m-2 ∧ j%2=0) :
    Answer a c P (3*a+i) (3*a+j) := by
  have :=s.sum;have :=s.offset;have :=s.l;have :=s.w;have :=s.e
  let R:=Interval.duo a c P (3*a+i) (3*a+j)
  refine ⟨(p.q _ (by omega)).mpr (by omega),⟨(p.q _ (by omega)).mpr (by omega),by unfold D;omega⟩,
    Shore.loss s (i:=i) (j:=j) (P:=R) ⟨kept s.toSize p.f (by omega) (by omega),.inl v,?_,
      ⟨⟨p.tip,by unfold D;omega⟩,by unfold D;omega⟩,?_,?_⟩⟩
  · intro z l;unfold R Interval.duo cut
    rw [p.q _ l,show ¬D a c (3*a+i) (3*a+z) ↔ z≠i by unfold D;omega,
      show ¬D a c (3*a+j) (3*a+z) ↔ z≠j by unfold D;omega];omega
  · intro z t l
    have b:z≠4*a+2:=by rintro rfl;exact p.two t.1.1
    have d:=t.1.2;have e:=t.2;unfold D at d e
    have :=(p.cap z (by omega)).mp t.1.1
    omega
  let l:=4*a+k+j+1
  let u:=4*a+k+m
  have w : 4*a+k+1≤l ∧ l≤u ∧ u≤5*a ∧ (u-l)%2=1 := by
    unfold l u;omega
  have t (z) (b:4*a+k+1≤z) (e:z<5*a) : R z ↔ l≤z ∧ z<u := by
    by_cases h:z=4*a+k+1
    · exact iff_of_false (fun p=>p.1.2 (by unfold D;omega)) (by unfold l;omega)
    unfold R Interval.duo cut D l u;rw [p.cap _ (by omega)]
    omega
  unfold ys
  rw [Rim.popAdd _ (j:=l) w.1 (by omega),Rim.popAdd _ (j:=u) w.2.1 w.2.2.1,
    pop0 (l:=4*a+k+1) (by intro z b e p;have :=(t _ b (by omega)).mp p;omega),
    popfull (by intro z b e;rw [t _ (by omega) (by omega)];omega),
    pop0 (by intro z b e p;have :=(t _ (by omega) e).mp p;omega)]
  omega
#print axioms Tri.arc
#print axioms Tri.shore
end
end Screen.DuoPass.FanFifth

