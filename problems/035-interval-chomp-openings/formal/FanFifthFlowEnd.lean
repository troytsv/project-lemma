import FanFifthFlow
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

theorem twoPop {l r : Nat} (p : l≤x) (q : x<r) (b : l≤y) (d : y<r) (h : x≠y)
    (t : ∀ z,l≤z→z<r→(P z ↔ z=x ∨ z=y)) : pop P l r=2 := by
  have v:=popDrop (P:=P) (Q:=fun z=>z=y) p q ((t _ p q).mpr (.inl rfl))
    (by intro z u w;rw [t _ u w];omega)
  rw [popSingle (P:=fun z=>z=y) b d rfl (by intros;assumption)] at v
  exact v.symm

theorem threePop {l r : Nat} (p : l≤x) (q : x<r) (b : l≤y) (d : y<r) (h : x≠y)
    (w : l≤u) (e : u<r) (c : u≠x) (f : u≠y)
    (t : ∀ z,l≤z→z<r→(P z ↔ z=x ∨ z=y ∨ z=u)) : pop P l r=3 := by
  have v:=popDrop (P:=P) (Q:=fun z=>z=x ∨ z=y) w e ((t _ w e).mpr (.inr (.inr rfl)))
    (by intro z u w;rw [t _ u w];omega)
  rw [twoPop p q b d h (by intros;rfl)] at v
  exact v.symm

theorem flowLoss (s : Bounds a c k m) (f : Room a c (3*a) P)
    (cap : ∀ z,P z→z≤4*a) (q0 : P (3*a)) (a0 : P (4*a))
    (few : pop (CrestPass.hole a P) (m+1) (k+1) ≤ 1)
    (ev : pop (CrestPass.hole a P) 2 (k+m)%2=0)
    (last : joint a k P m=first) (foot : joint a k P 1=behindH) (t : Flow)
    (start : (joint a k P (m-1),joint a k P (m-2))∈t.top)
    (low : (joint a k P 3,joint a k P 2)∈t.foot)
    (body : ∀ i,5≤i→i≤m-3→i%2=1→joint a k P i∈t.odd) : Loss a c off P := by
  have :=s.sum;have :=s.offset;have :=s.l;have :=s.w
  refine readBoard s.toSize s.e (by omega) f q0 cap (by omega) ?_
  intro n z b h g
  rw [onB.mpr a0]
  apply t.run n _ g (by omega) (fun i l u p=>body _ l (by omega) p) low foot
  rw [header,b,last,show 3+2*n+2=m-1 by omega,show 3+2*n+1=m-2 by omega]
  apply t.entry start h few
  rw [←b,splitCount _ _ _ _ (by omega),b,last,show 3+2*n+2=m-1 by omega,show 3+2*n+1=m-2 by omega] at ev
  exact ev

structure CutFlow (a c k m x i j : Nat) (P : Board) : Prop where
  f : Room a c (3*a) P
  cap : ∀ z,P z→z≤4*a
  par : i=2 ∧ 4≤j ∧ j≤m-2 ∧ j%2=0 ∨ i=3 ∧ j=k+(m-2)
  rangeX : x=0 ∨ ((2≤x ∧ x<m-1 ∨ k+6≤x ∧ x<k+m) ∧ x≠i ∧ x≠j)
  edge : i=3 → x≠k+(m-1) ∧ x≠m-2
  q : ∀ z,z≤a → (P (3*a+z) ↔ z≠1 ∧ z≠i ∧ z≠j ∧ z≠k+m ∧ (x=0 ∨ z≠x ∧ z≠m+1))

theorem CutFlow.loss (s : Bounds a c k m) (g : CutFlow a c k m x i j P) : Loss a c off P := by
  have :=s.sum;have :=s.offset;have :=s.l;have :=s.w;have :=s.e
  have par:=g.par;have pos:=g.rangeX;have ed:=g.edge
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
  rcases par with ⟨rfl,l,u,e⟩|⟨rfl,rfl⟩
  · have tw:=miss 2 (by omega) (by omega) (by omega) (by omega) (by omega)
    by_cases d:x=3
    · apply finish .pinch
      · rw [full (m-1) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega),
          body (m-2) (by omega) (by omega),decide_eq_true (by omega : k+(m-2)≠j ∧ m-2≠m ∧ k+(m-2)≠x)]
        cases decide (m-2≠1 ∧ m-2≠2 ∧ m-2≠j ∧ m-2≠x) <;> decide
      · rw [miss 3 (by omega) (by omega) (by omega) (by omega) (by omega),tw];decide
      intro z p w t
      rw [full _ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)];decide
    apply finish .low
    · rw [body (m-1) (by omega) (by omega),body (m-2) (by omega) (by omega),
        decide_eq_true (by omega : m-1≠1 ∧ m-1≠2 ∧ m-1≠j ∧ m-1≠x)]
      by_cases b:k+(m-1)=x
      · rw [decide_eq_false (by omega : ¬(k+(m-1)≠j ∧ m-1≠m ∧ k+(m-1)≠x)),
          decide_eq_true (by omega : k+(m-2)≠j ∧ m-2≠m ∧ k+(m-2)≠x)]
        cases decide (m-2≠1 ∧ m-2≠2 ∧ m-2≠j ∧ m-2≠x) <;> decide
      rw [decide_eq_true (by omega : k+(m-1)≠j ∧ m-1≠m ∧ k+(m-1)≠x)]
      cases decide (m-2≠1 ∧ m-2≠2 ∧ m-2≠j ∧ m-2≠x) <;>
        cases decide (k+(m-2)≠j ∧ m-2≠m ∧ k+(m-2)≠x) <;> decide
    · rw [full 3 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega),tw];decide
    exact fun z l u _=>glyph z (by omega) (by omega)
  have :=ed rfl
  apply finish .deep
  · rw [full (m-1) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega),
      body (m-2) (by omega) (by omega),decide_eq_true (by omega : m-2≠1 ∧ m-2≠3 ∧ m-2≠k+(m-2) ∧ m-2≠x),
      decide_eq_false (by omega : ¬(k+(m-2)≠k+(m-2) ∧ m-2≠m ∧ k+(m-2)≠x))];decide
  · rw [miss 3 (by omega) (by omega) (by omega) (by omega) (by omega),body 2 (by omega) (by omega),
      decide_eq_true (by omega : k+2≠k+(m-2) ∧ 2≠m ∧ k+2≠x)]
    cases decide (2≠1 ∧ 2≠3 ∧ 2≠k+(m-2) ∧ 2≠x) <;> decide
  exact fun z l u _=>glyph z (by omega) (by omega)
#print axioms CutFlow.loss
end
end Screen.DuoPass.FanFifth
