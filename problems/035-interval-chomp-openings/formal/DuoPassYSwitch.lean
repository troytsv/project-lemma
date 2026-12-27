import DuoPassYRecur
namespace Screen.DuoPass.Y
open Interval Current.Wide.Arch Current.Wide.Arch.CrestPass
open Current.Wide.Arch.Profile Current.Wide.Arch.CrestRead
noncomputable section
variable {a c k m i j x y t s b : Nat} {P Q : Board}
set_option maxRecDepth 5000
set_option maxHeartbeats 1200000

open Screen.Coast Cycle
variable {r z u v : Nat} {W : Board}

theorem switchEnds (s : Bounds a c k m) (g : OpenOdd a c k m P) (p : Pairs a k m P)
    (l : 4≤i) (u : i≤m) (e : i%2=0) (v : P (4*a+k+i))
    (w : x=i-1 ∧ y=k+i+1 ∨ y=i-1 ∧ x=k+i+1) :
    cut a c P (3*a+x) (3*a+y) ∧
    OpenOdd a c k m (duo a c P (3*a+x) (3*a+y)) ∧
    block a (duo a c P (3*a+x) (3*a+y))<block a P := by
  have :=s.sum;have :=s.offset;have :=s.w;have :=s.l
  have b := strip s g.f (i:=i) (by omega) u v
  have ly : P (3*a+(i-1)) := (p.lo _ (by omega) (by omega) (by omega)).mpr
    (by rw [show 3*a+(i-1)+1=3*a+i by omega];exact b _ (by omega) (by omega))
  have hy : P (3*a+(k+i+1)) := by
    rw [←Nat.add_assoc,←Nat.add_assoc]
    exact (p.hi _ l u e).mp (by rw [Nat.add_assoc];exact b _ (by omega) (by omega))
  have px : P (3*a+x) := by rcases w with w|w <;> first | rwa [w.1] | rwa [w.2]
  have py : cut a c P (3*a+x) (3*a+y) := by
    refine ⟨?_,by unfold D;omega⟩
    rcases w with w|w <;> first | rwa [w.1] | rwa [w.2]
  have z (j : Nat) := pairRemains (P:=P) (x:=x) (y:=y) (z:=j) s (by omega) (by omega)
    (by omega) (by omega)
  refine ⟨py,stage s g (by omega) (by omega) (by omega) (by omega) px py ?_ ?_⟩
  · have t : duo a c P (3*a+x) (3*a+y) (4*a+k+i) :=
      ⟨⟨v,by unfold D;omega⟩,by unfold D;omega⟩
    rw [popSingle (by omega) (by omega) t (by
      intro z l u w;have :=w.1.2;have :=w.2;unfold D at *;omega)]
  right
  refine ⟨i,l,u,e,?_,?_,?_,?_,?_⟩
  · intro j l u; exact (z _ (by omega) (by omega)).mpr ⟨b _ l u,by omega⟩
  · rw [z _ (by omega) (by omega)];omega
  · rw [Nat.add_assoc (3*a),z _ (by omega) (by omega)];omega
  · intro j l u o ne
    have q := p.lo j l u o
    rw [Nat.add_assoc] at q ⊢
    rw [z _ (by omega) (by omega),z _ (by omega) (by omega),q];apply and_congr_right;intro;omega
  intro j l u o ne
  have q := p.hi j l u o
  rw [Nat.add_assoc (3*a) k, Nat.add_assoc (3*a) (k+j)] at q ⊢
  rw [z _ (by omega) (by omega),z _ (by omega) (by omega),q];apply and_congr_right;intro;omega

theorem neighbor (s : Bounds a c k m) (g : OpenOdd a c k m P)
    (l : 3≤x) (u : x≤a) (w : P (3*a+x))
    (o : pop (cut a c P (3*a+x)) (4*a+k+3) (5*a)%2=1) :
    ∃ y, cut a c P (3*a+x) (3*a+y) ∧
    OpenOdd a c k m (duo a c P (3*a+x) (3*a+y)) ∧
    block a (duo a c P (3*a+x) (3*a+y))<block a P := by
  have :=s.sum;have :=s.offset;have :=s.w;have :=s.l;have :=s.e;have :=s.odd
  obtain ⟨z,l',u',v⟩ := popPoint (show pop (cut a c P (3*a+x)) (4*a+k+3) (5*a) ≠ 0 by omega)
  have aa : Apart k m x := by have := v.2;unfold D at this;unfold Apart;omega
  obtain ⟨y,d⟩ : ∃ y, Close x y := by
    by_cases t : x%2=1
    · exact ⟨x+1,.inl ⟨t,rfl⟩⟩
    exact ⟨x-1,.inr ⟨by omega,by omega⟩⟩
  have bb : Apart k m y := by unfold Close at d; unfold Apart at *;omega
  have c' := d
  unfold Close at c'
  have yb : 3≤y ∧ y≤a := by unfold Apart at bb;omega
  by_cases erase : ∃ t, 4*a+k+3≤t ∧ t<5*a ∧ cut a c P (3*a+x) t ∧ D a c (3*a+y) t
  · obtain ⟨t,l'',u'',p,q⟩:=erase
    obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le (show 4*a+k≤t by omega)
    have r : (x=i-1 ∧ y=i ∨ y=k+i ∧ x=k+i+1) ∧ i%2=0 ∧ 4≤i := by
      have := p.2;unfold D at q this;omega
    rcases g.paired with m'|⟨j,f⟩
    · rcases r.1 with a|b
      · exact ⟨_,switchEnds s g m' r.2.2 (by omega) r.2.1 p.1 (.inl ⟨a.1,rfl⟩)⟩
      exact ⟨_,switchEnds s g m' r.2.2 (by omega) r.2.1 p.1 (.inr ⟨rfl,b.2⟩)⟩
    have := unique s g.f f l'' u'' p.1
    rcases r.1 with a|b
    · exact False.elim (f.low (by rwa [show j-1=x by omega]))
    exact False.elim (f.high (by rwa [show 3*a+k+(j+1)=3*a+x by omega]))
  have safe : ∀ t, 4*a+k+3≤t → t<5*a → cut a c P (3*a+x) t → ¬D a c (3*a+y) t :=
    fun t l r v z => erase ⟨t,l,r,v,z⟩
  have mem : P (3*a+y) := by
    obtain ⟨j,h,e⟩ : ∃ j, (x=j ∧ y=j+1 ∨ y=j ∧ x=j+1) ∧ j%2=1 := by
      rcases c' with ⟨o,b⟩|⟨o,b⟩
      · exact ⟨x,.inl ⟨rfl,b.symm⟩,o⟩
      exact ⟨y,.inr ⟨rfl,b.symm⟩,o⟩
    have pair : P (3*a+j) ↔ P (3*a+(j+1)) := by
      unfold Apart at aa bb
      by_cases h' : j≤m
      · rw [←Nat.add_assoc]
        rcases g.paired with p|⟨i,p⟩
        · exact p.lo _ (by omega) (by omega) e
        have := unique s g.f p l' u' v.1
        have :=v.2;have :=safe _ l' u' v;unfold D at *
        exact p.lo _ (by omega) (by omega) e (by omega)
      obtain ⟨i,rfl⟩:=Nat.exists_eq_add_of_le (show k≤j by omega)
      rw [←Nat.add_assoc (3*a) (k+i),←Nat.add_assoc (3*a)]
      rcases g.paired with p|⟨n,p⟩
      · exact p.hi _ (by omega) (by omega) (by omega)
      have := unique s g.f p l' u' v.1
      have :=v.2;have :=safe _ l' u' v;unfold D at *
      exact p.hi _ (by omega) (by omega) (by omega) (by omega)
    rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact pair.mp w
    exact pair.mpr w
  have p : cut a c P (3*a+x) (3*a+y) := ⟨mem, by unfold D;omega⟩
  exact ⟨_,p,regular s g d aa bb safe o w p⟩

#print axioms neighbor

end
end Screen.DuoPass.Y

