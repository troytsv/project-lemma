import CoastPassContacts
namespace Screen.Coast
open Interval Layers Current.Wide.Arch
noncomputable section
variable {a c k n i j r x y z t b : Nat} {P Q W : Board}
set_option maxHeartbeats 1200000


theorem arc (s : Bounds a c k n) (h : earlier a c n P) (b : x<4*a)
    (p : goodAt a c off P x) : ∃ i, x=3*a+i ∧ 2≤i ∧ i≤n ∧ i%2=0 := by
  have :=s.sum;have :=s.offset;have :=s.l;have :=s.w;have :=s.e
  have f := room s h
  by_cases l : x≤3*a
  · exact False.elim (CoastPass.initial s.toSize s.e f (by unfold base;omega) l p)
  obtain ⟨i,rfl⟩:=Nat.exists_eq_add_of_le (by omega : 3*a≤x)
  by_cases v : i≤n
  · by_cases e : i%2=1
    · exact False.elim ((oddQ s h (by omega) e (Nat.le_refl k) (by omega) (.inl rfl)).reject p)
    exact ⟨i,rfl,by omega,v,by omega⟩
  by_cases u : i≤k
  · exact False.elim ((CoastPass.center s.toSize s.e f (by unfold base;omega)
      (by omega) u).reject p)
  exact False.elim (((oddQ s h (i:=n-1) (j:=i) (by omega) (by omega)
    (by omega) (by omega) (.inr (by omega))).flip (by unfold D;omega)).reject p)

theorem excludeQ (s : Bounds a c k n) (h : earlier a c n P) (g : Gaps a c k n)
    (b : x<4*a) : ¬goodAt a c off P x := by
  have :=s.sum;have :=s.offset;have :=s.l;have :=s.w;have :=s.e
  intro p
  obtain ⟨i,rfl,l,u,e⟩:=arc s h b p
  by_cases z : i=n
  · subst i; exact (capQ s h g).reject p
  exact (lagQ s h g (i:=i) (j:=i-1) ⟨l,by omega,e⟩ (by omega) (by omega) (by omega)).reject p

theorem excludeB (s : Bounds a c k n) (h : earlier a c n P) (g : Gaps a c k n)
    (b : 5*a<x) (u : x<base a n) : ¬goodAt a c off P x := by
  have :=s.sum;have :=s.offset;have :=s.l;have :=s.w;have :=s.e
  unfold base at u
  obtain ⟨j,rfl⟩:=Nat.exists_eq_add_of_le (by omega : 5*a≤x)
  let i := j+2-j%2
  have d : slot n i := by unfold i slot; omega
  exact ((lagQ s h g (j:=j) d (by omega) (by unfold i;omega)
    (by unfold i;omega)).flip (by unfold i D;omega)).reject

#print axioms arc
#print axioms excludeQ
#print axioms excludeB
end
end Screen.Coast
