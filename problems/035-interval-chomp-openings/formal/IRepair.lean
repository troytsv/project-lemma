import IPocket
namespace Isle
open Interval Layers EvenH
noncomputable section
variable {a c r d x y b i j l k t v z n m s q u w p : Nat} {P Q : Board}
theorem takePocket (g : Shape a c r d m) (s : Pocket a c r d i P) (z : left a P i%2=1) :
    ∃ j, j<i ∧ T a P j ∧ cs a (cut a c P (a+j)) 0 i=0 := by
  have := g.eq; have := g.len; have := g.wideI; have := g.big
  have := g.even; have := g.par; have := g.step
  have := s.early
  by_cases q : T a P 0
  · refine ⟨0,by have := s.two; omega,q,pop0 ?_⟩
    intro y _ h p; have := p.2; unfold D at this; omega
  obtain ⟨j,_,u,t⟩ := popPoint (show left a P i≠0 by omega)
  refine ⟨j,u,t,pop0 ?_⟩
  intro y _ h p
  exact q (s.row.2.2 _ p.1 _ (.inr (by omega)) (by unfold D; omega))

theorem repair (g : Shape a c r d m) (s : Pocket a c r d i P)
    (z : recoverable a r i P) :
    ∃ x, a≤x ∧ P x ∧ fullBand a r i (cut a c P x) := by
  rcases z with l|l
  · obtain ⟨j,h,p,v⟩ := takePocket g s l.1
    have := takeLeft g.frame s.early h p (c:=c)
    refine ⟨a+j,by omega,p,?_⟩
    unfold fullBand; omega
  by_cases v : Layers.right a r P i%2=1
  · obtain ⟨j,u,h,p⟩ := popPoint (show Layers.right a r P i≠0 by omega)
    have := takeRight g.frame u h p (c:=c)
    refine ⟨a+j,by omega,p,?_⟩
    unfold fullBand; omega
  obtain ⟨j,_,h,p⟩ := popPoint (show cs a P 0 i≠0 by omega)
  have := takeC g.frame s.early h p
  refine ⟨2*a+j,by omega,p,?_⟩
  unfold fullBand; omega

theorem disturb (g : Shape a c r d m) (s : Pocket a c r d i P)
    (w : fullBand a r i P) (l : a≤x) (p : P x) :
    recoverable a r i (cut a c P x) := by
  unfold fullBand at w; unfold recoverable
  rcases s.slot g l p with h|⟨u,h⟩|⟨u,h⟩
  · obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le l
    have := takeLeft g.frame s.early (j:=j) (by omega) (P:=P) p; omega
  · obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le l
    have := takeRight g.frame (i:=i) (j:=j) (by omega) (by omega) (P:=P) p; omega
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le u
  have := takeC g.frame s.early (j:=j) (by omega) (P:=P) p; omega


end
end Isle
