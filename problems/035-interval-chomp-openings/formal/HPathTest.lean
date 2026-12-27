import HClue
namespace EvenH
open Interval Layers
open EvenBase (triple)
noncomputable section
variable {a c r d x y b i j l k t v z n : Nat} {P Q : Board}
variable {m s q : Nat}

theorem caseW (g : FieldG a c r d m s) (f : Held a c d m s P) (l : 1≤t) (h : t≤m+1) :
    goodAt a c (triple a) P (a+(s+t)) ↔ pathTest a m (trim a d m s P) t := by
  have := g.eq; have := g.len; have := g.width; have := g.big
  have := g.even; have := g.dEven; have := g.par; have := g.step
  have := g.room; have := g.zone
  rw [testWindow g (f.bottom g) (by omega) (by omega) (.inr (by omega)),
    show min (s+t) s=s by omega,pathTest]
  by_cases e : t<m
  · rw [show max (s+t-m) s=s+0 by omega,wPop g,prevW g f l e,xPop g (by omega)]
    have k : m-t-1+t+1=m := by omega
    omega
  have z : ds a P (s+t-m) s=0 := pop0 (by intro; omega)
  rw [z,Nat.add_zero]
  by_cases q : t=m
  · subst t
    rw [show max (s+m-m) s=s+0 by omega,wPop g,xPop g (by omega)]; omega
  have k : t=m+1 := by omega
  subst t
  have v : cs a P s (s+(m+1))=Xn (trim a d m s P) m+1 := by
    unfold cs
    rw [←Nat.add_assoc,pop,ite_eq_left (by omega),bit1 (f.mid g _ (by omega) (by omega)),
        ←xPop g (by omega)]
    rfl
  rw [show max (s+(m+1)-m) s=s+1 by omega,wPop g,v]; omega

theorem clueTest (g : FieldG a c r d m s) (f : Held a c d m s P) :
    (triple a P ∨ ∃ x, x<2*a+s ∧ goodAt a c (triple a) P x) ↔
      clue a m (trim a d m s P) := by
  have := g.eq; have := g.len; have := g.width; have := g.big
  have := g.even; have := g.dEven; have := g.par; have := g.step
  have := g.room; have := g.zone
  have k := f.bottom g
  constructor
  · rintro (v|⟨x,h,w⟩)
    · exact False.elim (v.1 (Ready.ends g.toFrame k.front (by omega) (by omega)))
    by_cases u : x<a
    · exact False.elim (f.quiet g ⟨_,u,w⟩)
    by_cases l : 2*a≤x
    · obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le l
      exact False.elim ((k.protect g (j:=j) (by omega)).blocks w.2)
    obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_gt u)
    have y := (listB g k (by omega)).mp w
    have := y.2.1
    have lo : s<i := Nat.lt_of_not_ge (fun t=>f.lowFails g t w)
    obtain ⟨t,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_lt lo)
    exact ⟨t,(caseW g f (by omega) (by omega)).mp w⟩
  rintro ⟨t,v⟩
  have u : 1≤t ∧ t≤m+1 := by unfold pathTest at v; omega
  exact .inr ⟨_,by show a+(s+t)<2*a+s; omega,(caseW g f u.1 u.2).mpr v⟩

theorem gateC (g : FieldG a c r d m s) :
    Local a c (triple a) (deck a d) (2*a+s) (line a d m) (clue a m) := by
  have := g.eq; have := g.len; have := g.width; have := g.big
  have := g.even; have := g.dEven; have := g.par; have := g.step
  have := g.room; have := g.zone
  refine ⟨fun _ f=>clueTest g f,?_⟩
  intro Q f j h _
  change Held a c d m s Q at f
  unfold line at h
  by_cases k : j<2*m
  · have t := f.midHit g (j:=s+j) (by omega) (by omega)
    rw [show 2*a+(s+j)=2*a+s+j by omega] at t
    obtain ⟨x,u,w⟩ := t; exact .inr ⟨x,by omega,w⟩
  obtain ⟨i,l,v⟩ := f.lowHit g (j:=s+j-a) (by omega) (by omega)
  rw [show 3*a+(s+j-a)=2*a+s+j by omega] at v
  exact .inr ⟨_,by show a+i<2*a+s; omega,v⟩

#print axioms gateC

end
end EvenH
