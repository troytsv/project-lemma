import MiddleSwitchSolidAnswer
namespace Screen.Coast
open Interval Layers Current.Wide.Arch Current.Wide.Arch.Profile
open Current.Wide.Arch.CrestRead Current.Wide.Arch.CrestPass
noncomputable section
variable {a c k n i j x y t m s b d : Nat} {P : Board} {f : Nat → Joint}
set_option maxRecDepth 5000
set_option maxHeartbeats 1500000

namespace Shear
open Narrow
variable (h : Bounds a c k n) (g : Field a c k n j x y P)
include h g

theorem Field.base (p : P t) (r : t≤4*a) : ¬goodAt a c off P t := by
  have :=h.sum;have :=h.offset;have :=h.l;have :=h.w
  have :=g.small;have :=g.large
  by_cases low : t≤3*a
  · exact g.lower h low
  by_cases mid : t<3*a+j
  · by_cases one : t=3*a+1
    · rw [one]
      exact ((g.lowAnswer h (i:=2) (by omega) (by omega)).flip (by unfold D;omega)).reject
    obtain ⟨i,rfl⟩:=Nat.exists_eq_add_of_le (by omega : 3*a≤t)
    exact (g.lowAnswer h (i:=i) (by omega) (by omega)).reject
  by_cases top : t=4*a
  · rw [top]
    obtain ⟨i,l,u,p⟩:=g.free h
    exact ((g.highAnswer h (by omega) (by omega) p).flip (by unfold D;omega)).reject
  exact (g.highAnswer h (by omega) (by omega) p).reject

theorem Field.win : Loss a c off P := by
  have :=h.sum;have :=h.offset;have :=h.l;have :=h.w
  have :=g.small;have :=g.large
  induction t : count P (5*a) using Nat.strongRecOn generalizing P with
  | ind m ih =>
    refine Interval.recursion.mpr ⟨id,?_⟩
    rintro ⟨i,p,v⟩
    by_cases low : i≤4*a
    · exact g.base h p low ⟨p,v⟩
    have u:=g.cap i p
    obtain ⟨z,l,r,q,d⟩:=popOther (by omega) u p g.ev
    obtain ⟨w,_,drop⟩:=Narrow.upperPair (a:=a) (by omega) (by omega) (by omega) (by omega)
      p q (Ne.symm d) c
    have dec := size_down (Q:=duo a c P i z) (fun _ p=>p.1.1) p
      (fun p=>p.1.2 (.inl rfl)) (5*a) (by omega)
    apply (Interval.recursion.mp v).2
    refine ⟨z,⟨q,by unfold D;omega⟩,?_⟩
    change Loss a c off (duo a c P i z)
    refine ih _ (t ▸ dec) ⟨g.small,g.large,CrestPass.kept h.toSize g.f (by omega) (by omega),
      fun x r=>g.cap x r.1.1,?_,g.shape,?_⟩ rfl
    · intro x e
      rw [w _ (by omega),g.row _ e]
    have :=drop (4*a+1) (4*a+j) (by omega) u l r (by omega)
    have :=g.ev
    omega
end Shear

theorem shearSolid (s : Bounds a c k n) (small : 4≤j) (large : j≤n-3)
    (f : Room a c (3*a) P) (cap : ∀ z,P z→z<4*a+j)
    (row : ∀ t,t≤a→(P (3*a+t) ↔ t≠j ∧ t≠k+n ∧ t≠x ∧ t≠y))
    (shape : (j<x ∧ x≤k+n-2 ∧ x≠n ∧ y=n ∧ (x<n → x%2=0 ∨ x=n-1)) ∨
      (x=n ∧ y=n-1) ∨ (j<x ∧ x<n-1 ∧ x%2=1 ∧ y=k+x+1))
    (ev : pop P (4*a+1) (4*a+j)%2=0) : Loss a c off P :=
  Shear.Field.win (j:=j) (x:=x) (y:=y) s ⟨small,large,f,cap,row,shape,ev⟩

#print axioms shearSolid
end
end Screen.Coast

