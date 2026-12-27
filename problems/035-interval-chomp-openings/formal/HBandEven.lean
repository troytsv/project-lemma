import HBandDrop
namespace EvenH
open Interval Layers
open EvenBase (triple)
noncomputable section
variable {a c r d x y b i j l k t v z n : Nat} {P Q : Board}

def recoverable (a r i : Nat) (P : Board) :=
  left a P i%2=1 ∧ right a r P i%2=0 ∨
  left a P i%2=0 ∧ right a r P i%2≠cs a P 0 i%2

theorem recoverBand (g : Frame a c r d) (s : Band a c r d i P)
    (z : recoverable a r i P) :
    ∃ x, a≤x ∧ P x ∧ fullBand a r i (cut a c P x) := by
  rcases z with l|l
  · obtain ⟨j,h,p,v⟩ := takeU g s l.1
    have := takeLeft g s.early h p (c:=c)
    refine ⟨a+j,by omega,p,?_⟩
    unfold fullBand; omega
  by_cases v : right a r P i%2=1
  · obtain ⟨j,u,h,p⟩ := popPoint (show right a r P i≠0 by omega)
    have := takeRight g u h p (c:=c)
    refine ⟨a+j,by omega,p,?_⟩
    unfold fullBand; omega
  obtain ⟨j,_,h,p⟩ := popPoint (show cs a P 0 i≠0 by omega)
  have := takeC g s.early h p
  refine ⟨2*a+j,by omega,p,?_⟩
  unfold fullBand; omega

theorem disrupt (g : Frame a c r d) (s : Band a c r d i P)
    (w : fullBand a r i P) (l : a≤x) (p : P x) :
    recoverable a r i (cut a c P x) := by
  unfold fullBand at w; unfold recoverable
  rcases s.slot g l p with h|⟨u,h⟩|⟨u,h⟩
  · obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le l
    have := takeLeft g s.early (j:=j) (by omega) (P:=P) p; omega
  · obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le l
    have := takeRight g (i:=i) (j:=j) (by omega) (by omega) (P:=P) p; omega
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le u
  have := takeC g s.early (j:=j) (by omega) (P:=P) p; omega

theorem bandLoss (g : Frame a c r d) (wide : 4*c≤a+4)
    (s : Band a c r d i P) (w : fullBand a r i P) : Loss a c (triple a) P := by
  induction e : count P (2*a+i) using Nat.strongRecOn generalizing P with
  | ind k ih =>
    refine recursion.mpr ⟨s.shut g,?_⟩
    rintro ⟨x,p,t⟩
    by_cases h : x<a
    · exact shieldAll g wide s p h w t
    have u := Nat.le_of_not_gt h
    have f := s.above u
    obtain ⟨y,l,q,v⟩ := recoverBand g f (disrupt g s w u p)
    have j := dropSize a c p _ (s.cap _ p)
    have k' := dropSize a c q _ (f.cap _ q)
    exact (recursion.mp t).2 ⟨y,q,ih _ (by omega) (f.above l) v rfl⟩

theorem oddBand (g : Frame a c r d) (wide : 4*c≤a+4)
    (s : Band a c r d i P) (z : recoverable a r i P) : ¬Loss a c (triple a) P := by
  intro w
  obtain ⟨x,l,p,f⟩ := recoverBand g s z
  exact (recursion.mp w).2 ⟨x,p,bandLoss g wide (s.above l) f⟩

#print axioms bandLoss

end
end EvenH
