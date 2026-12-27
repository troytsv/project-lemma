import GCWindowEdge
namespace EvenG
open Interval Layers EvenH
noncomputable section
variable {a c r d x y b i j l k t v z n m s q u w p : Nat} {P Q : Board}

theorem Seal.reduced (g : F a c r d m s) (f : Seal a c d m P) :
    (bell d m P ∨ ∃ x, x<2*a+d ∧ win a c d m P x) ↔ wake a d m (shore a d m P) := by
  have := g.eq; have := g.len; have := g.width; have := g.big
  have := g.even; have := g.dEven; have := g.par; have := g.step
  have := g.room; have := g.zone
  have k := f.low g
  constructor
  · rintro (v|⟨x,h,w⟩)
    · exact False.elim (flag g k.front v)
    by_cases u : x<a
    · exact False.elim (f.quiet g ⟨_,u,w⟩)
    by_cases l : 2*a≤x
    · obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le l
      exact False.elim (f.guardC g (j:=j) (by omega) w.2)
    obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_gt u)
    have y := (EvenG.listB g k (by omega)).mp w
    have := y.2.1
    have lo : d<i := Nat.lt_of_not_ge (fun t=>f.lowFails g t w)
    obtain ⟨t,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_lt lo)
    exact ⟨t,by omega,by omega,(f.high g (by omega) (by omega)).mp w⟩
  rintro ⟨t,l,h,v⟩
  exact .inr ⟨_,by show a+(d+t)<2*a+d; omega,(f.high g l h).mpr v⟩

theorem gateD (g : F a c r d m s) :
    Local a c (bell d m) (inner a d) (2*a+d) (coast a d m) (wake a d m) := by
  have := g.eq; have := g.len; have := g.width; have := g.big
  have := g.even; have := g.dEven; have := g.par; have := g.step
  have := g.room; have := g.zone
  refine ⟨fun _ f=>Seal.reduced g f,?_⟩
  intro Q f j h _
  change Seal a c d m Q at f
  unfold coast at h
  by_cases k : j<2*m-2
  · have t := f.midHit g (j:=d+j) (by omega) (by omega)
    rw [show 2*a+(d+j)=2*a+d+j by omega] at t
    obtain ⟨x,u,w⟩ := t; exact .inr ⟨x,by omega,w⟩
  obtain ⟨i,l,v⟩ := f.lowHit g (j:=d+j-a) (by omega) (by omega) (by omega)
  rw [show 3*a+(d+j-a)=2*a+d+j by omega] at v
  exact .inr ⟨_,by show a+i<2*a+d; omega,v⟩

theorem fromD (g : F a c r d m s) :
    Local a c off (Physical.Board a c) (8*a-2*c+(2*a+d)) (coast a d m) (wake a d m) := by
  have := g.eq; have := g.len; have := g.width; have := g.big
  have := g.even; have := g.dEven; have := g.par; have := g.step
  have := g.room; have := g.zone
  exact (fromG g).link (fun _ _=>.inr (by omega))
    (fun j _=>fullAfter g.grid.region (by omega) j) (by omega) (gateD g)

#print axioms fromD
end
end EvenG
