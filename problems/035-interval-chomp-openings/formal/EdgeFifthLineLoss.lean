import EdgeFifthLineMate
namespace Screen.DuoPass.EdgeFifth.Solo
open Interval Current.Wide.Arch Current.Wide.Arch.Profile Current.Wide.Arch.CrestRead Current.Wide.Arch.CrestPass
open Screen.Coast Current.Wide.Arch.CoastPass
noncomputable section
variable {a c k m i j u v l b x y : Nat} {P Q W : Board}
set_option maxHeartbeats 1200000
set_option maxRecDepth 5000

theorem Line.done (s : Bounds a c k m) (p : Line a c k m u P)
    (odd : mass a k P (m-2)%2=1)
    (two : 2<u → ¬goodAt a c off P (3*a+2))
    (rest : ∀ i, rear k m u i → P (3*a+i) → ¬goodAt a c off P (3*a+i)) :
    Loss a c off P := by
  have :=s.sum;have :=s.offset;have :=s.w;have :=s.l;have :=p.low;have :=p.high
  refine Interval.recursion.mpr ⟨id,?_⟩
  rintro ⟨x,h,w⟩
  by_cases l : x≤3*a ∨ x=4*a+k+u
  · exact p.lower s odd l ⟨h,w⟩
  have :=p.stop x h
  by_cases e : x=4*a
  · subst x;exact p.answerA s odd ⟨h,w⟩
  obtain ⟨i,rfl⟩:=Nat.exists_eq_add_of_le (by omega : 3*a≤x)
  have g : i≠1 := by intro t;subst i;exact p.q1 h
  have b : i≤k+(m-2) := by
    by_cases t : i≤k+(m-2)
    · exact t
    obtain ⟨z,rfl⟩:=Nat.exists_eq_add_of_le (by omega : k≤i)
    exact False.elim (p.gap _ (by omega) (by omega) h)
  by_cases q : u≤i ∧ i≤k+u
  · exact p.cover s odd q.1 q.2 ⟨h,w⟩
  by_cases d : i=2
  · subst i;exact two (by omega) ⟨h,w⟩
  exact rest i (by unfold rear;omega) h ⟨h,w⟩

theorem Lane.loss (s : Bounds a c k m) (p : Lane a c k m u P) : Loss a c off P := by
  induction t : count P (5*a) using Nat.strongRecOn generalizing P with
  | ind n ih =>
    refine p.toLine.done s p.odd (p.answerTwo s) ?_
    intro i v h
    by_cases e : 2<u
    · obtain ⟨j,b,r⟩:=p.mate s v h e
      have :=s.sum;have :=s.offset;have :=s.w;have :=s.l
      have bound : 3*a+i<5*a := by unfold rear at v;have :=p.high;omega
      have dec :=size_down (Q:=Interval.duo a c P (3*a+i) (3*a+j))
        (fun _ q=>q.1.1) h (fun q=>q.1.2 (.inl rfl)) (5*a) bound
      exact (show Answer a c P (3*a+i) (3*a+j) from ⟨h,b,ih _ (t ▸ dec) r rfl⟩).reject
    exact p.smallest s v h (by have :=p.low;omega)
#print axioms Lane.loss
end
end Screen.DuoPass.EdgeFifth.Solo
