import FanFifthEndRow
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

open FifthHigh
theorem CurrentRow.three (s : Bounds a c k m) (p : CurrentRow a c k m P) :
    Answer a c P (3*a+3) (4*a) := by
  have :=s.sum;have :=s.offset;have :=s.l;have :=s.w;have :=s.e
  let R:=Interval.duo a c P (3*a+3) (4*a)
  have q (z) (b:z≤a) : R (3*a+z) ↔ z≠3 ∧ z<k+m := by
    unfold R Interval.duo cut D;rw [p.q _ b];omega
  have hi (z) (l:4*a+k<z) (u:z<5*a) :
      R z ↔ 4*a+k+5≤z ∧ z<4*a+k+m := by
    by_cases b:z≤4*a+k+3
    · exact iff_of_false (fun r=>r.1.2 (by unfold D;omega)) (by omega)
    unfold R Interval.duo cut D;rw [p.cap _ (by omega)];omega
  refine ⟨(p.q _ (by omega)).mpr (by omega),⟨by rw [show 4*a=3*a+a by omega,p.q _ (by omega)];omega,
    by unfold D;omega⟩,Dawn.fall s (evenTop s) (closeBoth s).1 (closeBoth s).2 (P:=R) ?_ ?_ ?_
    (by rw [q _ (by omega)];omega) (by unfold Night;rw [q _ (by omega)];omega)⟩
  · refine ⟨kept s.toSize p.f (by omega) (by omega),(q 0 (by omega)).mpr (by omega),
      (q 1 (by omega)).mpr (by omega),⟨⟨p.tip,by unfold D;omega⟩,by unfold D;omega⟩,?_⟩
    intro z r u;have t:=r.1.2;have b:=r.2;unfold D at t b
    by_cases d:z<4*a+k+2
    · have c:z≠4*a+2:=by rintro rfl;exact p.two r.1.1
      omega
    have :=(p.cap _ (by omega)).mp r.1.1;omega
  · unfold hs
    rw [threePop (by omega : 1≤3) (by omega) (by omega : 1≤k+m) (by omega) (by omega)
      (by omega : 1≤a) (by omega) (by omega) (by omega)
      (by intro z l u;unfold CrestPass.hole;rw [q _ (by omega)];omega)]
  unfold ys
  rw [Rim.popAdd _ (j:=4*a+k+5) (by omega) (by omega),
    Rim.popAdd _ (j:=4*a+k+m) (by omega : 4*a+k+5≤4*a+k+m) (by omega),
    pop0 (l:=4*a+k+1) (by intro z l u t;have :=(hi _ (by omega) (by omega)).mp t;omega),
    popfull (by intro z l u;rw [hi _ (by omega) (by omega)];omega),
    pop0 (by intro z l u t;have :=(hi _ (by omega) (by omega)).mp t;omega)]
  omega

theorem CurrentRow.shore (s : Bounds a c k m) (p : CurrentRow a c k m P)
    (v : i=2 ∧ 4≤j ∧ j≤m-2 ∧ j%2=0 ∨ i=3 ∧ j=k+(m-2)) :
    Answer a c P (3*a+i) (3*a+j) := by
  have :=s.sum;have :=s.offset;have :=s.l;have :=s.w;have :=s.e
  let R:=Interval.duo a c P (3*a+i) (3*a+j)
  refine ⟨(p.q _ (by omega)).mpr (by omega),⟨(p.q _ (by omega)).mpr (by omega),by unfold D;omega⟩,
    Shore.loss s (i:=i) (j:=j) (P:=R) ⟨kept s.toSize p.f (by omega) (by omega),v,?_,
      ⟨⟨p.tip,by unfold D;omega⟩,by unfold D;omega⟩,?_,?_⟩⟩
  · intro z l;unfold R Interval.duo cut
    rw [p.q _ l,show ¬D a c (3*a+i) (3*a+z) ↔ z≠i by unfold D;omega,
      show ¬D a c (3*a+j) (3*a+z) ↔ z≠j by unfold D;omega];omega
  · intro z t l
    have b:z≠4*a+2:=by rintro rfl;exact p.two t.1.1
    have d:=t.1.2;have e:=t.2;unfold D at d e
    have :=(p.cap z (by omega)).mp t.1.1
    omega
  let l:=if i=2 then 4*a+k+j+1 else 4*a+k+5
  let u:=if i=2 then 4*a+k+m else 4*a+k+(m-2)
  have w : 4*a+k+1≤l ∧ l≤u ∧ u≤5*a ∧ (u-l)%2=1 := by
    unfold l u;repeat' first|omega|split
  have t (z) (b:4*a+k+1≤z) (e:z<5*a) : R z ↔ l≤z ∧ z<u := by
    by_cases h:z=4*a+k+1
    · exact iff_of_false (fun p=>p.1.2 (by unfold D;omega)) (by unfold l;split <;>omega)
    unfold R Interval.duo cut D l u;rw [p.cap _ (by omega)]
    repeat' first|omega|split
  unfold ys
  rw [Rim.popAdd _ (j:=l) w.1 (by omega),Rim.popAdd _ (j:=u) w.2.1 w.2.2.1,
    pop0 (l:=4*a+k+1) (by intro z b e p;have :=(t _ b (by omega)).mp p;omega),
    popfull (by intro z b e;rw [t _ (by omega) (by omega)];omega),
    pop0 (by intro z b e p;have :=(t _ (by omega) e).mp p;omega)]
  omega
#print axioms CurrentRow.three
#print axioms CurrentRow.shore
end
end Screen.DuoPass.FanFifth
