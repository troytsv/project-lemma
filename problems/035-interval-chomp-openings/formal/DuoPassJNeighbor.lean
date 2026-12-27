import DuoPassJTerminal
namespace Screen.DuoPass.Y.Jump
open Interval Current.Wide.Arch Current.Wide.Arch.CrestPass
open Current.Wide.Arch.Profile Current.Wide.Arch.CrestRead
noncomputable section
variable {a c k m i j x y t s b : Nat} {P Q : Board}
set_option maxRecDepth 5000
set_option maxHeartbeats 1200000

open Screen.Coast Cycle
variable {r z u v : Nat} {W : Board}

theorem Position.neighbor (s : Bounds a c k m) (g : Position a c k m j t P)
    (l : 2≤x) (u : x≤a) (w : P (3*a+x))
    (o : pop (cut a c P (3*a+x)) (4*a+k+3) (5*a)%2=1) :
    Reply a c k m j x P := by
  have :=s.sum;have :=s.offset;have :=s.w;have :=s.l;have :=s.e;have :=s.odd
  have :=g.l;have :=g.u;have :=g.o;have :=g.e;have :=g.tl;have :=g.tu

  have nx : x≠j := fun p=>g.miss (p ▸ w)
  by_cases alt : x=2 ∨ x=j+1
  · obtain ⟨y,d⟩ : ∃ y, x=2 ∧ y=j+1 ∨ y=2 ∧ x=j+1 := by
      rcases alt with h|h
      · exact ⟨_,.inl ⟨h,rfl⟩⟩
      exact ⟨_,.inr ⟨rfl,h⟩⟩
    by_cases erase : ∃ t, 4*a+k+3≤t ∧ t<5*a ∧ cut a c P (3*a+x) t ∧ D a c (3*a+y) t
    · obtain ⟨z,l',u',p,q⟩:=erase
      have r :=g.top _ p.1;have :=p.2;unfold D at q this
      have t' : z=4*a+k+(j+1) := by omega
      rcases g.lay with m'|⟨i,f⟩
      · exact g.handle s m' (by omega) (by omega) (by omega) (show P (4*a+k+(j+1)) by rw [←t'];exact p.1) w (by omega)
      have :=f.unique s g l' u' p.1;have :=f.lower;omega
    exact g.two s d o (fun t l r v z=>erase ⟨t,l,r,v,z⟩) w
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
    have :=g.top _ p.1
    rcases g.lay with m'|⟨j,f⟩
    · exact g.handle s m' (by omega) (by omega) r.2.1 p.1 w (by omega)
    have := f.unique s g l'' u'' p.1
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
        rcases g.lay with p|⟨i,p⟩
        · exact p.lo _ (by omega) (by omega) e (by omega)
        have := p.unique s g l' u' v.1
        have :=v.2;have :=safe _ l' u' v;unfold D at *
        exact p.lo _ (by omega) (by omega) e (by omega) (by omega)
      obtain ⟨i,rfl⟩:=Nat.exists_eq_add_of_le (show k≤j by omega)
      rw [←Nat.add_assoc (3*a) (k+i),←Nat.add_assoc (3*a)]
      rcases g.lay with p|⟨n,p⟩
      · exact p.hi _ (by omega) (by omega) (by omega)
      have := p.unique s g l' u' v.1
      have :=v.2;have :=safe _ l' u' v;unfold D at *
      exact p.hi _ (by omega) (by omega) (by omega) (by omega)
    rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact pair.mp w
    exact pair.mpr w
  have p : cut a c P (3*a+x) (3*a+y) := ⟨mem, by unfold D;omega⟩
  exact g.regular s d aa bb (by omega) (by omega) safe o w p

#print axioms Position.neighbor

end
end Screen.DuoPass.Y.Jump

