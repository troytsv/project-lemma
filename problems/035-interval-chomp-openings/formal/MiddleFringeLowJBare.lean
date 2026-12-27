import MiddleFringeLowJNorth

namespace Screen.Coast.LowJ
open Interval Current.Wide.Arch Screen.DuoPass Screen.DuoPass.FanFifth
noncomputable section
variable {a c k m x y z i j t v : Nat} {P Q : Board}
set_option maxHeartbeats 1400000
set_option maxRecDepth 5000
open Current.Wide.Arch.Profile Current.Wide.Arch.CrestRead Current.Wide.Arch.CrestPass
open Screen.DuoPass.EdgeFifth.Solo

structure Plain (a c k m x i j : Nat) (P : Board) : Prop where
  f : Room a c (3*a) P
  cap : ∀ z,P z→z≤4*a
  par : i=2 ∧ j=k+(m-2)
  rangeX : x=0 ∨ (3≤x ∧ x<m-3 ∨ k+4≤x ∧ x<k+(m-2))
  q : ∀ z,z≤a → (P (3*a+z) ↔ z≠1 ∧ z≠i ∧ z≠j ∧ z≠k+m ∧ (x=0 ∨ z≠x ∧ z≠m+1))

theorem Plain.loss (s : Bounds a c k m) (g : Plain a c k m x i j P) : Loss a c off P := by
  have :=s.sum;have :=s.offset;have :=s.l;have :=s.w;have :=s.e
  have par:=g.par;have pos:=g.rangeX
  have few : pop (CrestPass.hole a P) (m+1) (k+1) ≤ 1 := by
    by_cases d:x=0
    · rw [pop0 (by intro z l u h;exact h ((g.q _ (by omega)).mpr (by omega)))];omega
    rw [popSingle (x:=m+1) (P:=CrestPass.hole a P) (by omega) (by omega)
      (by unfold CrestPass.hole;rw [g.q _ (by omega)];omega) (by intro z l u h;unfold CrestPass.hole at h;rw [g.q _ (by omega)] at h;omega)]
    omega
  have ev : pop (CrestPass.hole a P) 2 (k+m)%2=0 := by
    have t:=twoPop (P:=fun z=>z=i ∨ z=j) (by omega : 2≤i) (by omega : i<k+m)
      (by omega : 2≤j) (by omega) (by omega) (by intros;rfl)
    by_cases b:x=0
    · rw [popEq (Q:=fun z=>z=i ∨ z=j) (by intro z l u;unfold CrestPass.hole;rw [g.q _ (by omega)];omega),t]
    let W:=fun z=>z=i ∨ z=j ∨ z=x
    have h:=threePop (P:=W) (by omega : 2≤i) (by omega : i<k+m) (by omega : 2≤j) (by omega) (by omega)
      (by omega : 2≤x) (by omega) (by omega) (by omega) (by intros;rfl)
    have d:=popDrop (P:=CrestPass.hole a P) (Q:=W) (by omega : 2≤m+1) (by omega : m+1<k+m)
      (by unfold CrestPass.hole;rw [g.q _ (by omega)];omega)
      (by intro z l u;unfold W CrestPass.hole;rw [g.q _ (by omega)];omega)
    omega
  have body (z) (l:1≤z) (u:z≤m) : joint a k P z=
      ⟨decide (z≠1 ∧ z≠i ∧ z≠j ∧ z≠x),true,
        decide (k+z≠j ∧ z≠m ∧ k+z≠x),true⟩ := by
    simp only [joint,Joint.mk.injEq,Nat.add_assoc (3*a) k,Nat.add_assoc (2*a) k]
    refine ⟨Bool.eq_iff_iff.mpr ?_,onB.mpr (g.f.haveAt _ (by omega) (by omega)),
      Bool.eq_iff_iff.mpr ?_,onB.mpr (g.f.haveAt _ (by omega) (by omega))⟩
    all_goals rw [onB,g.q _ (by omega),decide_eq_true_eq];omega


  have glyph (z) (l:1≤z) (u:z≤m) : joint a k P z∈glyphs := by
    rw [body _ l u]
    cases decide (z≠1 ∧ z≠i ∧ z≠j ∧ z≠x) <;> cases decide (k+z≠j ∧ z≠m ∧ k+z≠x) <;> decide
  have full (z) (l:2≤z) (u:z<m) (p:z≠i) (b:z≠j) (d:z≠x) (e:k+z≠j) (h:k+z≠x) : joint a k P z=solid := by
    rw [body _ (by omega) (by omega),decide_eq_true (by omega : z≠1 ∧ z≠i ∧ z≠j ∧ z≠x),
      decide_eq_true (by omega : k+z≠j ∧ z≠m ∧ k+z≠x)];rfl
  have miss (z) (l:1≤z) (u:z<m) (p:z=1 ∨ z=i ∨ z=x) (e:k+z≠j) (h:k+z≠x) : joint a k P z=behindH := by
    rw [body _ l (by omega),decide_eq_false (by omega : ¬(z≠1 ∧ z≠i ∧ z≠j ∧ z≠x)),
      decide_eq_true (by omega : k+z≠j ∧ z≠m ∧ k+z≠x)];rfl
  have lastJ : joint a k P m=first := by
    rw [body _ (by omega) (by omega),decide_eq_true (by omega : m≠1 ∧ m≠i ∧ m≠j ∧ m≠x),
      decide_eq_false (by omega : ¬(k+m≠j ∧ m≠m ∧ k+m≠x))];rfl
  have o:=miss 1 (by omega) (by omega) (by omega) (by omega) (by omega)
  have finish:=flowLoss s g.f g.cap ((g.q 0 (by omega)).mpr (by omega))
    (show P (4*a) by rw [show 4*a=3*a+a by omega,g.q _ (by omega)];omega) few ev lastJ o

  obtain ⟨rfl,rfl⟩:=par
  have top := full (m-1) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  have end₂ : joint a k P (m-2)=first := by
    rw [body (m-2) (by omega) (by omega),
      decide_eq_true (by omega : m-2≠1 ∧ m-2≠2 ∧ m-2≠k+(m-2) ∧ m-2≠x),
      decide_eq_false (by omega : ¬(k+(m-2)≠k+(m-2) ∧ m-2≠m ∧ k+(m-2)≠x))]
    rfl
  have foot:=miss 2 (by omega) (by omega) (by omega) (by omega) (by omega)
  by_cases h:x=3
  · apply finish .deep
    · rw [top,end₂];decide
    · rw [miss 3 (by omega) (by omega) (by omega) (by omega) (by omega),foot];decide
    exact fun z l u _=>glyph z (by omega) (by omega)
  apply finish .low
  · rw [top,end₂];decide
  · rw [full 3 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega),foot];decide
  exact fun z l u _=>glyph z (by omega) (by omega)
#print axioms Plain.loss
end
end Screen.Coast.LowJ
