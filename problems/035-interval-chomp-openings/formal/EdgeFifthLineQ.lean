import EdgeFifthLineGuard
namespace Screen.DuoPass.EdgeFifth.Solo
open Interval Current.Wide.Arch Current.Wide.Arch.Profile Current.Wide.Arch.CrestRead Current.Wide.Arch.CrestPass
open Screen.Coast Current.Wide.Arch.CoastPass
noncomputable section
variable {a c k m i j u v l b x y : Nat} {P Q W : Board}
set_option maxHeartbeats 1200000
set_option maxRecDepth 5000

theorem Line.cover (s : Bounds a c k m) (p : Line a c k m u P)
    (odd : mass a k P (m-2)%2=1) (l : u≤i) (v : i≤k+u) :
    ¬goodAt a c off P (3*a+i) := by
  have :=s.sum;have :=s.offset;have :=s.w;have :=s.l;have :=p.low;have :=p.high
  let R:=cut a c P (3*a+i)
  have ready : Ready a c R:=p.f.toReady.keep s.toSize (by omega)
  have cap (z) (w : R z) : z≤4*a :=
    (p.stop z w.1).resolve_right fun h=>w.2 (by unfold D;omega)
  have a0 : ink R (4*a)=true := onB.mpr ⟨p.top,by unfold D;omega⟩
  have diag (z) (h : z<a) : R (2*a+z) ↔ z≠a := by
    simp only [R,cut,D,p.f.haveAt _ (by omega : 2*a≤2*a+z) (by omega),true_and];omega
  have qrow (z) (h : z<a) : R (3*a+z) ↔ P (3*a+z) ∧ z≠i ∧ z≠1 := by
    have ng : P (3*a+z) → z≠1 := by intro t e;subst z;exact p.q1 t
    exact ⟨fun w=>⟨w.1,by have :=w.2;unfold D at this;omega,ng w.1⟩,
      fun w=>⟨w.1,by have :=w.2.1;unfold D;omega⟩⟩
  intro good
  by_cases it : i=2
  · subst i
    have eq : mass a k R (m-2)=mass a k P (m-2) := by
      apply massEq
      intro z h
      simp only [R,cut,D];exact and_iff_left (by omega)
    refine Nat.zero_ne_one ((Line.read (Q:=R) twoOk s p (by omega) (by omega)
      (.inl rfl) (by omega) ready cap a0 (by unfold Intact;omega) diag qrow
      ?_ ?_ (by intro _;rw [eq];exact odd) (by intro w;contradiction)).mp good.2)
    · intro t ht
      unfold voidV at ht
      obtain rfl : t=7 := by omega
      rw [decide_eq_true (by omega : m≠2),decide_eq_true (by omega : m-1≠2),
        decide_eq_true (by omega : k+m≠a)]
      decide
    rw [decide_eq_true (by omega : k+2≠2),decide_eq_true (by omega : k+1≠2)]
    decide
  refine Nat.zero_ne_one ((Line.read (Q:=R) preventOk s p (by omega) (by omega)
    (.inl rfl) (by omega) ready cap a0 (by unfold Intact;omega) diag qrow
    ?_ ?_ (by intro w;contradiction) (by intro w;contradiction)).mp good.2)
  · intro t ht
    unfold voidV at ht
    rw [decide_eq_true (by omega : k+m≠a)]
    by_cases z : i=m
    · subst i
      obtain rfl : t=7 := by omega
      rw [decide_eq_true (by omega : m-1≠m)];simp [prevent,pair,first]
    rw [decide_eq_true (by omega : m≠i)]
    by_cases z : i=m-1
    · subst i
      obtain rfl : t=7 := by omega
      simp [prevent,pair,first]
    rw [decide_eq_true (by omega : m-1≠i)]
    rcases show t=7 ∨ t=15 ∨ t=16 by omega with rfl|rfl|rfl <;> decide
  rw [decide_eq_true (by omega : 2≠i)]
  by_cases z : i=k+2
  · subst i
    rw [decide_eq_true (by omega : k+1≠k+2)];simp [prevent,solid,first,behindH]
  rw [decide_eq_true (by omega : k+2≠i)]
  cases decide (k+1≠i) <;> decide

theorem Line.answerA (s : Bounds a c k m) (p : Line a c k m u P)
    (odd : mass a k P (m-2)%2=1) : ¬goodAt a c off P (4*a) := by
  have :=s.sum;have :=s.offset;have :=s.w;have :=s.l;have :=p.low;have :=p.high
  let R:=Interval.duo a c P (4*a) (3*a+(m+1))
  apply Answer.reject (y:=3*a+(m+1))
  refine ⟨p.top,⟨p.center _ (by omega) (by omega),by unfold D;omega⟩,?_⟩
  have cap (z) (w : R z) : z≤4*a :=
    (p.stop z w.1.1).resolve_right fun h=>w.2 (by unfold D;omega)
  have diag (z) (h : z<a) : R (2*a+z) ↔ z≠a := by
    simp only [R,Interval.duo,cut,D,p.f.haveAt _ (by omega : 2*a≤2*a+z) (by omega),true_and];omega
  have qrow (z) (h : z<a) : R (3*a+z) ↔ P (3*a+z) ∧ z≠1 ∧ z≠m+1 := by
    have ng : P (3*a+z) → z≠1 := by intro t e;subst z;exact p.q1 t
    exact ⟨fun w=>⟨w.1.1,ng w.1.1,by have :=w.2;unfold D at this;omega⟩,
      fun w=>⟨⟨w.1,by unfold D;omega⟩,by have :=w.2.2;unfold D;omega⟩⟩
  have eq : mass a k R (m-2)=mass a k P (m-2) := by
    apply massEq
    intro z h
    exact ⟨fun w=>w.1.1,fun w=>⟨⟨w,by unfold D;omega⟩,by unfold D;omega⟩⟩
  refine (Line.read (Q:=R) removeOk s p (by omega) (by omega) (.inr (.inr rfl)) (by omega)
    ((p.f.toReady.keep s.toSize (by omega)).keep s.toSize (by omega))
    cap (offB.mpr fun v=>v.1.2 (.inl rfl)) (by unfold Intact;omega) diag qrow
    ?_ ?_ (by intro _;rw [eq];exact odd) (by intro w;contradiction)).mpr rfl
  · intro t ht
    unfold voidV at ht
    rw [decide_eq_true (by omega : m≠1),decide_eq_true (by omega : m-1≠1),
      decide_eq_true (by omega : k+m≠a)]
    rcases show t=15 ∨ t=16 by omega with rfl|rfl <;> decide
  rw [decide_eq_true (by omega : k+2≠1),decide_eq_true (by omega : k+1≠1)]
  decide
#print axioms Line.cover
#print axioms Line.answerA
end
end Screen.DuoPass.EdgeFifth.Solo
