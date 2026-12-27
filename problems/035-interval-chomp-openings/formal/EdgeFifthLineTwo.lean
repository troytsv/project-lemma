import EdgeFifthLineQ
namespace Screen.DuoPass.EdgeFifth.Solo
open Interval Current.Wide.Arch Current.Wide.Arch.Profile Current.Wide.Arch.CrestRead Current.Wide.Arch.CrestPass
open Screen.Coast Current.Wide.Arch.CoastPass
noncomputable section
variable {a c k m i j u v l b x y : Nat} {P Q W : Board}
set_option maxHeartbeats 1200000
set_option maxRecDepth 5000

theorem Line.two (s : Bounds a c k m) (p : Line a c k m u P)
    (h : Hidden m j) (f : Ready a c Q) (cap : ∀ y, Q y → y≤4*a)
    (drow : ∀ z, z<a → Q (2*a+z)) (a0 : Q (4*a))
    (qrow : ∀ z, z<a → (Q (3*a+z) ↔ P (3*a+z) ∧ z≠2 ∧ z≠j))
    (massEq : mass a k Q (m-2)%2=if j=m+1 then 1 else 0)
    (ps : links a m Q) : Loss a c off Q := by
  have :=s.sum;have :=s.offset;have :=s.w;have :=s.l;have :=p.low;have :=p.high
  have diag (z) (v : z<a) : Q (2*a+z) ↔ z≠a := iff_of_true (drow z v) (by omega)
  have hi : k+m≠a := by omega
  by_cases z : j=m+1
  · refine (Line.read (Q:=Q) oddOk s p (by omega) (by omega) h (by omega) f cap
      (onB.mpr a0) (by unfold Intact;omega) diag qrow ?_ ?_
      (by intro _;rw [massEq,ite_eq_left z]) (fun _=>ps)).mpr rfl
    · intro t ht
      unfold voidV at ht
      rw [decide_eq_true (by omega : m≠2),decide_eq_true (by omega : m-1≠2),decide_eq_true hi]
      rcases show t=15 ∨ t=16 by omega with rfl|rfl <;> decide
    rw [decide_eq_true (by omega : k+2≠2),decide_eq_true (by omega : k+1≠2)]
    decide
  refine (Line.read (Q:=Q) evenOk s p (by omega) (by omega) h (by omega) f cap
    (onB.mpr a0) (by unfold Intact;omega) diag qrow ?_ ?_
    (by intro _;rw [massEq,ite_eq_right z]) (fun _=>ps)).mpr rfl
  · intro t ht
    unfold voidV at ht
    rw [decide_eq_true (by omega : m≠2),decide_eq_true (by omega : m-1≠2),decide_eq_true hi]
    obtain rfl : t=7 := by omega
    decide
  rw [decide_eq_true (by omega : k+2≠2),decide_eq_true (by omega : k+1≠2)]
  decide

structure Lane (a c k m u : Nat) (P : Board) : Prop extends Line a c k m u P where
  odd : mass a k P (m-2)%2=1
  twin : ∀ z, 3≤z → z+1<u → z%2=1 → (P (3*a+z) ↔ P (3*a+(z+1)))

theorem Lane.answerTwo (s : Bounds a c k m) (p : Lane a c k m u P)
    (h : 2<u) : ¬goodAt a c off P (3*a+2) := by
  have :=s.sum;have :=s.offset;have :=s.w;have :=s.l;have :=p.low;have :=p.high
  obtain ⟨j,g⟩:∃ j, (j=m+1 ∧ (u%2=0 → P (3*a+(u-1)))) ∨
      (j=u ∧ u%2=0 ∧ ¬P (3*a+(u-1))) := by
    by_cases e : u%2=0 → P (3*a+(u-1))
    · exact ⟨_,.inl ⟨rfl,e⟩⟩
    exact ⟨_,.inr ⟨rfl,by exact Classical.byContradiction fun l=>e (fun v=>False.elim (l v)),
      fun q=>e (fun _=>q)⟩⟩
  apply Answer.reject (y:=3*a+j)
  refine ⟨p.q2,⟨p.center _ (by omega) (by omega),by unfold D;omega⟩,?_⟩
  let R:=Interval.duo a c P (3*a+2) (3*a+j)
  have q (z) (l : z<a) : R (3*a+z) ↔ P (3*a+z) ∧ z≠2 ∧ z≠j := by
    unfold R Interval.duo cut D
    rw [and_assoc];apply and_congr_right;intro _
    omega
  refine p.toLine.two (Q:=R) s (by unfold Hidden;omega)
    ((p.f.toReady.keep s.toSize (by omega)).keep s.toSize (by omega)) ?_ ?_
    ⟨⟨p.top,by unfold D;omega⟩,by unfold D;omega⟩ q ?_ ?_
  · intro z y
    exact (p.stop z y.1.1).resolve_right fun e=>y.2 (by unfold D;omega)
  · intro z h; exact ⟨⟨p.f.haveAt _ (by omega) (by omega),by unfold D;omega⟩,by unfold D;omega⟩
  · have :=p.odd
    rcases g with g|g
    · rw [ite_eq_left g.1,massEq (Q:=P)];exact p.odd
      intro z l
      exact ⟨fun v=>v.1.1,fun w=>⟨⟨w,by unfold D;omega⟩,by unfold D;omega⟩⟩
    have drop := massLoss (Q:=R) s (p.center j (by omega) (by omega)) (.inl (by omega)) (by
      intro z l
      unfold R Interval.duo cut D
      rw [and_assoc];apply and_congr_right;intro _
      omega)
    rw [ite_eq_right (by omega : ¬j=m+1)];omega
  intro z l v e
  rw [q z (by omega),q (z+1) (by omega)]
  by_cases d : z+1<u
  · rw [p.twin z l d e]
    simp [show z≠2 by omega,show z+1≠2 by omega,show z≠j by omega,show z+1≠j by omega]
  by_cases c : z+1=u
  · have fill:=p.center (z+1) (by omega) (by omega)
    rw [and_iff_right fill]
    rcases g with g|g
    · rw [and_iff_right (show P (3*a+z) by rw [show z=u-1 by omega]; exact g.2 (by omega))]
      omega
    have ne : ¬P (3*a+z) := by rw [show z=u-1 by omega];exact g.2.2
    exact iff_of_false (fun t=>ne t.1) (by omega)
  rw [and_iff_right (p.center z (by omega) (by omega)),
    and_iff_right (p.center (z+1) (by omega) (by omega))]
  omega
#print axioms Lane.answerTwo
end
end Screen.DuoPass.EdgeFifth.Solo
