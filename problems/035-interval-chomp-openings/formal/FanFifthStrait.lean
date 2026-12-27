import FanFifthQuay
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

theorem Bank.north (s : Bounds a c k m) (p : Bank a c k m i j P) {t:Nat} (l:i<t) (right: i=m-3 → P (4*a)) (u:t≤m) :
    ¬goodAt a c off P (2*a+(k+t)) := by
  have :=s.l;have :=s.w;have :=s.sum;have :=s.offset;have :=p.l;have :=p.u;have :=p.keys
  have h1 : ¬P (3*a+1) := by rw [p.q _ (by omega)];omega
  have d:=p.even (Q:=P) s (fun _ _ _=>Iff.rfl)
  by_cases v:t<m
  · exact (northN s p.f (p.q0 s) h1 (by omega) v ((p.q _ (by omega)).mpr (by omega))
      (fun _ _ _=>(p.q _ (by omega)).mpr (by omega)) false d).reject
  obtain rfl:t=m:=by omega
  by_cases e:P (4*a)
  · exact (northM s p.f (p.q0 s) h1
      ((p.q _ (by omega)).mpr ⟨by omega,by omega,by omega,.inr ⟨by omega,e⟩⟩) d).reject
  by_cases b:j=2
  · by_cases z:i=4
    · refine (northQ2 s p.f (p.q0 s) ?_).reject
      intro j v w;rw [p.q j (by omega)];omega
    exact False.elim (e (right (by omega)))
  exact (p.nm s e b).reject

theorem Bank.matching (s : Bounds a c k m) (p : Bank a c k m i j P) (key:i=4) (d:Match m x y) :
    Answer a c P (3*a+x) (3*a+(k+y)) := by
  have :=s.l;have :=s.w;have :=s.sum;have :=s.offset;have :=p.l;have :=p.u;have :=p.keys
  have :=d.range
  let R:=Interval.duo a c P (3*a+x) (3*a+(k+y))
  have top:R (4*a) ↔ P (4*a):=⟨fun v=>v.1.1,fun v=>⟨⟨v,by unfold D;omega⟩,by unfold D;omega⟩⟩
  refine ⟨(p.q _ (by omega)).mpr (by omega),⟨(p.q _ (by omega)).mpr (by omega),by unfold D;omega⟩,
    tilesBoard (P:=R) (x:=j) s d (kept s.toSize p.f (by omega) (by omega)) (by omega) (by omega) ?_ ?_⟩
  · intro z h;rw [top];unfold R Interval.duo cut D;rw [p.q _ h]
    by_cases e:P (4*a) <;> simp [e] <;> omega
  intro z h;have :=p.t _ h.1.1;have :=h.1.2;have :=h.2;unfold D at *;omega

theorem Bank.far (s : Bounds a c k m) (p : Bank a c k m i j P) (key:i=m-3) (l:2≤x) (u:x≤m-2) (t:P (3*a+x)) :
    Answer a c P (3*a+x) (3*a+(k+m-2)) := by
  have :=s.l;have :=s.w;have :=s.sum;have :=s.offset;have :=p.l;have :=p.u;have :=p.keys
  have vx:=(p.q _ (by omega)).mp t
  let R:=Interval.duo a c P (3*a+x) (3*a+(k+m-2))
  have top:R (4*a) ↔ P (4*a):=⟨fun v=>v.1.1,fun v=>⟨⟨v,by unfold D;omega⟩,by unfold D;omega⟩⟩
  have q (z) (h:z<a) : R (3*a+z) ↔ z≠1 ∧ z≠i ∧ z≠j ∧ z≠x ∧
      (z<k+m-2 ∨ z=k+m-1 ∧ P (4*a)) := by
    unfold R Interval.duo cut D;rw [p.q _ h];by_cases e:P (4*a) <;> simp [e] <;> omega
  refine ⟨t,⟨(p.q _ (by omega)).mpr (by omega),by unfold D;omega⟩,
    cycleBoard (P:=R) s (kept s.toSize p.f (by omega) (by omega)) ((q 0 (by omega)).mpr (by omega))
      ?_ ?_ ?_ ?_ ?_ ?_⟩
  · intro z h;have :=p.t _ h.1.1;have :=h.2;unfold D at *;omega
  · rw [q _ (by omega)];omega
  · rw [q _ (by omega)];omega
  · rw [top,q _ (by omega)];by_cases e:P (4*a) <;> simp [e] <;> omega
  · rw [pop0];omega
    intro z l u h;exact h ((q _ (by omega)).mpr (by omega))
  rw [offB.mpr (show ¬R (3*a+1) by rw [q _ (by omega)];omega),
    CrestPass.countThree (i:=j) (j:=i) (x:=x) (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega) (by omega) (by
      intro z l u;unfold CrestPass.hole;rw [q _ (by omega)];omega)]
  rfl

end
end Screen.DuoPass.FanFifth
