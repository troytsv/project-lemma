import MiddleFringeLowJSlice

namespace Screen.Coast.LowJ
open Interval Current.Wide.Arch Screen.DuoPass Screen.DuoPass.FanFifth
noncomputable section
variable {a c k m x y z i j t v : Nat} {P Q : Board}
set_option maxHeartbeats 1400000
set_option maxRecDepth 5000
open Current.Wide.Arch.Profile Current.Wide.Arch.CrestRead Current.Wide.Arch.CrestPass
open Screen.DuoPass.EdgeFifth.Solo

open FifthHigh
theorem Slice.shore (s : Bounds a c k m) (p : Slice a c k m P)
    (v : i=2 ∧ (4≤j ∧ j≤m-2 ∧ j%2=0 ∨ j=k+(m-2))) :
    Answer a c P (3*a+i) (3*a+j) := by
  have :=s.sum;have :=s.offset;have :=s.l;have :=s.w;have :=s.e
  let R:=Interval.duo a c P (3*a+i) (3*a+j)
  refine ⟨(p.q _ (by omega)).mpr (by omega),⟨(p.q _ (by omega)).mpr (by omega),by unfold D;omega⟩,
    ?_⟩
  have t (z) (l:z≤a) : R (3*a+z) ↔ z≠i ∧ z≠j ∧ z≠k+m := by
    unfold R Interval.duo cut
    rw [p.q _ l,show ¬D a c (3*a+i) (3*a+z) ↔ z≠i by unfold D;omega,
      show ¬D a c (3*a+j) (3*a+z) ↔ z≠j by unfold D;omega];omega
  have cap (z) (t:R z) (l:4*a+1<z) : (4≤j ∧ j≤m-2 ∧ j%2=0 → 4*a+k+j<z ∧ z<4*a+k+m) ∧ (j=k+(m-2) → 4*a+k+3≤z ∧ z<4*a+k+(m-2)) := by
    have b:z≠4*a+2:=by rintro rfl;exact p.two t.1.1
    have d:=t.1.2;have e:=t.2;unfold D at d e
    have :=(p.cap z (by omega)).mp t.1.1
    omega
  let l:=if j≤m then 4*a+k+j+1 else 4*a+k+3
  let u:=if j≤m then 4*a+k+m else 4*a+k+(m-2)
  have w : 4*a+k+1≤l ∧ l≤u ∧ u≤5*a ∧ (u-l)%2=1 := by
    unfold l u;repeat' first|omega|split
  have t' (z) (b:4*a+k+1≤z) (e:z<5*a) : R z ↔ l≤z ∧ z<u := by
    by_cases h:z=4*a+k+1
    · exact iff_of_false (fun p=>p.1.2 (by unfold D;omega)) (by unfold l;split <;>omega)
    unfold R Interval.duo cut D l u;rw [p.cap _ (by omega)]
    repeat' first|omega|split
  have odd : ys a k R%2=1 := by
    unfold ys
    rw [Rim.popAdd _ (j:=l) w.1 (by omega),Rim.popAdd _ (j:=u) w.2.1 w.2.2.1,
      pop0 (l:=4*a+k+1) (by intro z b e p;have :=(t' _ b (by omega)).mp p;omega),
      popfull (by intro z b e;rw [t' _ (by omega) (by omega)];omega),
      pop0 (by intro z b e p;have :=(t' _ (by omega) e).mp p;omega)]
    omega
  have tip : R (4*a+1) := ⟨⟨p.tip,by unfold D;omega⟩,by unfold D;omega⟩
  have f : Room a c (3*a) R := CrestPass.kept s.toSize p.f (by omega) (by omega)
  rcases v.2 with lo|hi
  · refine Shore.loss s (i:=i) (j:=j) ⟨f,.inl ⟨v.1,lo⟩,t,tip,?_,odd⟩
    intro z q b;have :=(cap z q b).1 lo;omega
  exact Bay.loss s (i:=i) (j:=j) ⟨f,⟨v.1,hi⟩,t,tip,fun z q b=>(cap z q b).2 hi,odd⟩

theorem Slice.three (s : Bounds a c k m) (p : Slice a c k m P) :
    Answer a c P (3*a+3) (4*a+1) := by
  have :=s.sum;have :=s.offset;have :=s.l;have :=s.w;have :=s.e
  let R:=Interval.duo a c P (3*a+3) (4*a+1)
  have q (z) (l:z≤a) : R (3*a+z) ↔ z≠3 ∧ z≠k+m := by
    unfold R Interval.duo cut D;rw [p.q _ l];omega
  have cap (z) (t:R z) (l:4*a<z) : 4*a+k+3<z ∧ z<4*a+k+m := by
    have b:z≠4*a+2:=by rintro rfl;exact p.two t.1.1
    have d:=t.1.2;have e:=t.2;unfold D at d e
    have :=(p.cap z (by omega)).mp t.1.1
    omega
  refine ⟨(p.q 3 (by omega)).mpr (by omega),⟨p.tip,by unfold D;omega⟩,
    FifthHigh.liftCore s (P:=R)
    ⟨CrestPass.kept s.toSize p.f (by omega) (by omega),(q 0 (by omega)).mpr (by omega),
      fun z l u=>(q z (by omega)).mpr (by omega),fun z t l=>by have :=cap _ t l;omega,?_,?_⟩
    ((q 1 (by omega)).mpr (by omega)) ⟨3,by omega,by omega,by rw [q _ (by omega)];omega⟩⟩
  · rw [twoPop (by omega : 1≤3) (by omega) (by omega : 1≤k+m) (by omega) (by omega)
      (by intro z l u;unfold CrestPass.hole;rw [q _ (by omega)];omega)]
  rw [Rim.popAdd _ (j:=4*a+k+4) (by omega) (by omega),
    Rim.popAdd _ (j:=4*a+k+m) (by omega : 4*a+k+4≤4*a+k+m) (by omega),
    pop0 (l:=4*a+k+1) (by intro z b e t;have :=cap _ t (by omega);omega),
    popfull (by intro z b e;unfold R Interval.duo cut D;rw [p.cap _ (by omega)];omega),
    pop0 (by intro z b e t;have :=cap _ t (by omega);omega)]
  omega
#print axioms Slice.shore
#print axioms Slice.three
end
end Screen.Coast.LowJ
