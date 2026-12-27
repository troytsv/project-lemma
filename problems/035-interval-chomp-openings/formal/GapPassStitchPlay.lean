import GapPassStitchLow
namespace Screen.Coast.GapPass
open Interval Current.Wide.Arch Current.Wide.Arch.Profile Current.Wide.Arch.CrestRead
noncomputable section
variable {a c k n m r i j t x y z : Nat} {P R : Board}
set_option maxHeartbeats 1200000
set_option maxRecDepth 5000

open CrestPass

namespace Pivot
variable {v b : Nat}

theorem Edge.loss (s:Bounds a c k n) (p:Edge a c k n v b P) : Loss a c off P := by
  have :=s.sum;have :=s.offset;have :=s.l;have :=s.w;have :=s.e
  induction t:count P (5*a) using Nat.strongRecOn generalizing P b with
  | ind r ih =>
    have :=p.idx
    refine Interval.recursion.mpr ⟨id,?_⟩
    rintro ⟨x,l,d⟩
    by_cases h:x≤3*a
    · exact Narrow.allLow s p.f (p.first 0 (by omega)) (p.first 1 (by omega))
        (p.upper _ (by omega) (by omega)) _ h ⟨l,d⟩
    by_cases h:4*a≤x
    · rcases (p.top x h).mp l with e|rfl
      · obtain ⟨y,rfl⟩:=Nat.exists_eq_add_of_le h
        exact ((Edge.exit s p (i:=k+n) (x:=y) (by omega) (by omega) (by omega) (by omega) (.inr rfl)).flip
          (by unfold D;omega)).reject ⟨l,d⟩
      exact ((Edge.last s p).flip (by unfold D;omega)).reject ⟨l,d⟩
    obtain ⟨j,rfl⟩:=Nat.exists_eq_add_of_le (show 3*a≤x by omega)
    by_cases z:j=1
    · subst j;exact (Edge.last s p).reject ⟨l,d⟩
    by_cases q:n≤j
    · exact (Edge.exit s p (x:=1) q (by omega) (by omega) (by omega) (.inl rfl)).reject ⟨l,d⟩
    have : j≠n-1:=fun e=>p.gap (e ▸ l)
    obtain ⟨y,w,m,g⟩:=Edge.pair s p (by omega) (by omega) l
    have dec:=size_down (Q:=duo a c P (3*a+j) (3*a+y)) (fun _ p=>p.1.1) l
      (fun p=>p.1.2 (.inl rfl)) (5*a) (by omega)
    exact (Interval.recursion.mp d).2 ⟨_,m,ih _ (t ▸ dec) g rfl⟩

#print axioms Edge.loss
end Pivot
end
end Screen.Coast.GapPass
