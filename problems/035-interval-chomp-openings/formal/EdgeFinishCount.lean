import EdgeEndsDefs
namespace Rim.EdgeFinish
open Interval EdgePass EdgeEnds
noncomputable section
variable {a c x y z i j : Nat} {P Q : Board} {I : Mark}

set_option maxHeartbeats 1000000

theorem fullNO (s : Size a c) (u : AllLow a c P) :
    N c P=c-2 ∧ O a c P=a+3-3*c := by
  have := s.width; have := s.offset
  unfold N O
  rw [popfull (by intro z _ r; exact u z (by omega)),popfull (by intro z _ r; exact u z r)]
  omega

theorem countStep {l r : Nat} (hi : r≤x+a) (p : P x) :
    pop (cut a c P x) l r + (if l≤x ∧ x<r then 1 else 0) = pop P l r := by
  split
  · exact dPop hi (by omega) (by omega) p
  exact cPop hi (by omega)

theorem cnt {l r : Nat} (hx : r≤x+a) (hy : r≤y+a)
    (p : P x) (q : P y) (d : ¬D a c x y) :
    pop (duo a c P x y) l r + (if l≤x ∧ x<r then 1 else 0) +
      (if l≤y ∧ y<r then 1 else 0) = pop P l r := by
  rw [Nat.add_right_comm]; unfold duo
  rw [countStep hy (show cut a c P x y from ⟨q,d⟩),countStep hx p]

theorem cntN (s : Size a c) (p : P x) (q : P y) (d : ¬D a c x y) :
    N c (duo a c P x y)+(if 3≤x ∧ x<c+1 then 1 else 0)+
      (if 3≤y ∧ y<c+1 then 1 else 0) = N c P := by
  have := s.width
  exact cnt (by omega) (by omega) p q d

theorem cntO (s : Size a c) (p : P x) (q : P y) (d : ¬D a c x y) :
    O a c (duo a c P x y)+(if c+1≤x ∧ x<a+4-2*c then 1 else 0)+
      (if c+1≤y ∧ y<a+4-2*c then 1 else 0) = O a c P := by
  have := s.offset
  exact cnt (by omega) (by omega) p q d

theorem cntZ (hx : c+1≤x) (hy : c+1≤y)
    (p : P x) (q : P y) (d : ¬D a c x y) :
    Z a c (duo a c P x y)+(if a+2≤x ∧ x<a+c+1 then 1 else 0)+
      (if a+2≤y ∧ y<a+c+1 then 1 else 0) = Z a c P :=
  cnt (by omega) (by omega) p q d

theorem sameHeads (s : Size a c) (hx : 3≤x) (hy : 3≤y)
    (ex : x<a ∨ a+3≤x) (ey : y<a ∨ a+3≤y) :
    edge a (duo a c P x y)=edge a P ∧ toe a (duo a c P x y)=toe a P := by
  unfold duo
  rw [sameEdge s (by omega) (by unfold rim; omega),sameToe s (by omega) (by omega),
    sameEdge s (by omega) (by unfold rim; omega),sameToe s (by omega) (by omega)]
  exact ⟨rfl,rfl⟩

theorem dropHeads (s : Size a c) (hx : 3≤x) (ex : x<a ∨ a+3≤x)
    (ey : rim a y) (q : P y) :
    edge a (duo a c P x y)+1=edge a P ∧ toe a (duo a c P x y)=toe a P := by
  have := s.width; have := s.offset
  have p : cut a c P x y := by
    unfold rim at ey
    exact survives q (by omega) (by omega)
  unfold duo
  rw [lessEdge s ey p,sameEdge s (by omega) (by unfold rim; omega)]
  unfold rim at ey
  rw [sameToe s (by omega) (by omega),sameToe s (by omega) (by omega)]
  exact ⟨rfl,rfl⟩

theorem floorD (s : Size a c) (u : Floor a c P) (hx : 3≤x) (hy : 3≤y)
    (ex : x<a-3 ∨ a≤x) (ey : y<a-3 ∨ a≤y) :
    Floor a c (duo a c P x y) :=
  (u.after s (lowerFlag s hx ex)).after s (lowerFlag s hy ey)

theorem safeN (s : Size a c) (u : Floor a c P) (n : N c P%2=0) : ¬mark a c P := by
  have := u.sum
  rintro (k|⟨_,_⟩)
  · exact k (u.quiet s)
  omega

theorem restrictX (s : Size a c) (u : Floor a c P) (n : N c P%2=0)
    (p : P x) (h : ¬mark a c (cut a c P x)) : 3≤x := by
  have := u.sum
  by_cases k : x≤2
  · have := s.width; have := s.offset
    have m : N c (cut a c P x)=N c P := cPop (by omega) (by omega)
    apply False.elim; apply h; right
    rw [zClear s k,m,bits (by omega),bits (by omega),bits (by omega)]
    have b := bit1 p
    have w : x=0 ∨ x=1 ∨ x=2 := by omega
    rcases w with rfl|rfl|rfl <;> simp <;> omega
  omega

theorem must (s : Size a c) (u : Floor a c P) (n : N c P%2=0)
    (b : toe a P=1) (p : P x) (h : ¬mark a c (cut a c P x)) :
    3≤x ∧ (x<a-3 ∨ a≤x) := by
  refine ⟨restrictX s u n p h,?_⟩
  by_cases l : x<a-3
  · exact .inl l
  by_cases r : x<a
  · exact False.elim (h (.inl (pinQ s u (by omega) r (.inl b))))
  omega

theorem mustZ (s : Size a c) (u : Floor a c P) (n : N c P%2=0)
    (l : 3≤x) (r : x≤c) (p : P x) (h : ¬mark a c (cut a c P x)) :
    Z a c (cut a c P x)%2=1 := by
  have := nStep s l (by omega) p
  have f := u.sum
  by_cases k : Z a c (cut a c P x)%2=0
  · apply False.elim; apply h; right
    rw [sameFlag s (by omega)]; omega
  omega

theorem truncZ (s : Size a c) (u : P (a+2)) :
    Z a c (cut a c P 3)=1 := by
  have := s.width; have := s.offset
  apply popSingle (by omega) (by omega) (survives u (by omega) (by omega))
  intro z l r p
  unfold cut D at p; omega

theorem anchorFour (s : Size a c) (u : Floor a c P) (n : N c P%2=0)
    (o : O a c P%2=0) (e : edge a P=1) (t : toe a P=1)
    (l : 3≤x) (r : x≤c) (k : low a c y) (p : P x) (q : P y)
    (z : Z a c (cut a c P x)%2=1) (f : Clear a c (duo a c P x y)) :
    Good a c (duo a c P x y) := by
  have := s.width; have := s.offset
  obtain ⟨i,j⟩ := k
  have d : ¬D a c x y := by unfold D; omega
  have nn := cntN s p q d
  have oo := cntO s p q d
  have zz : Z a c (duo a c P x y) = Z a c (cut a c P x) := cPop (by omega) (by omega)
  obtain ⟨ee,tt⟩ := sameHeads (P:=P) (x:=x) (y:=y) s (by omega) (by omega) (by omega) (by omega)
  apply ground s
  refine ⟨⟨floorD s u (by omega) (by omega) (by omega) (by omega),f⟩,?_⟩
  split at nn <;> split at nn <;> try omega
  split at oo <;> split at oo <;> try omega
  apply Line.four <;> omega

end
end Rim.EdgeFinish
